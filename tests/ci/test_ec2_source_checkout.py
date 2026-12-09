# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

"""Exercise the EC2 launcher and the rendered SSM source step without AWS."""

import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
from textwrap import dedent
import unittest


ROOT = Path(__file__).resolve().parents[2]
LAUNCHER = Path('tests/ci/run_ec2_test_framework.sh')
SSM_DIR = Path('tests/ci/cdk/cdk/ssm')
DOCUMENT = SSM_DIR / 'c6g_run_fips_tests_ssm_document.yaml'
AWS_STUB = '''
import json
import os
import sys
from zipfile import ZipFile

args = sys.argv[1:]
with open(os.environ['AWS_LOG'], 'a') as log:
    print(json.dumps(args), file=log)
responses = {
    ('sts', 'get-caller-identity'): '123456789012',
    ('ec2', 'run-instances'): os.environ.get('STUB_INSTANCE_ID', 'i-fixture'),
    ('ssm', 'describe-instance-information'): 'Online',
    ('ssm', 'create-document'): '',
    ('ssm', 'send-command'): 'command-fixture',
    ('ec2', 'terminate-instances'): '',
    ('ssm', 'delete-document'): '',
}
command = tuple(args[:2])
if command == ('ssm', 'list-commands'):
    query = args[args.index('--query') + 1]
    print({'Commands[*].Status': os.environ.get('SSM_STATUS', 'Success'),
           'Commands[*].TargetCount': 1, 'Commands[*].CompletedCount': 1}[query])
elif command == ('ssm', 'create-document') and os.environ.get('SSM_CREATE_ERROR'):
    print('An error occurred (DocumentAlreadyExists) when calling CreateDocument', file=sys.stderr)
    sys.exit(254)
elif command == ('ec2', 'run-instances') and os.environ.get('EC2_CREATE_ERROR'):
    print('Failed to launch instance', file=sys.stderr)
    sys.exit(254)
elif command == ('s3api', 'get-object'):
    with ZipFile(args[-1], 'w') as archive:
        archive.writestr('archive.txt', 'source from S3')
else:
    print(responses[command])
'''


class EC2SourceCheckoutTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        self.log = self.root / 'aws.jsonl'
        self.env = {
            'PATH': os.pathsep.join((str(self.bin), os.environ['PATH'])),
            'HOME': str(self.root),
            'AWS_LOG': str(self.log),
            'LC_ALL': 'C',
            'GIT_CONFIG_NOSYSTEM': '1',
            'GIT_ALLOW_PROTOCOL': 'file',
        }
        self.stub('aws', f'exec {shlex.quote(sys.executable)} -c {shlex.quote(AWS_STUB)} "$@"')
        self.stub('sleep', 'exit 0')
        for relpath in (LAUNCHER, Path('tests/ci/common_ssm_setup.sh'),
                        SSM_DIR / 'general_test_run_ssm_document.yaml'):
            destination = self.root / relpath
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / relpath, destination)

        self.remote = self.root / 'remote'
        self.git('init', '-q', '--object-format=sha1', '-b', 'main', str(self.remote), cwd=self.root)
        self.expected = self.commit('CodeBuild snapshot')
        self.git('checkout', '-qb', 'pr', cwd=self.remote)
        self.pr_tip = self.commit('New PR tip')
        self.git('update-ref', 'refs/pull/3892/head', self.pr_tip, cwd=self.remote)
        self.git('checkout', '-q', 'main', cwd=self.remote)
        self.default_tip = self.commit('New default tip')

    def stub(self, name, script):
        path = self.bin / name
        path.write_text(f'#!/bin/sh\n{script}\n')
        path.chmod(0o755)

    def run_command(self, args, cwd, *, env=None):
        return subprocess.run(args, cwd=cwd, env=self.env if env is None else env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=20)

    def git(self, *args, cwd):
        result = self.run_command(['git', *args], cwd)
        self.assertEqual(result.returncode, 0, result.stdout)
        return result.stdout.strip()

    def commit(self, contents):
        (self.remote / 'fixture.txt').write_text(contents)
        self.git('add', 'fixture.txt', cwd=self.remote)
        self.git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid',
                 'commit', '-qm', contents, cwd=self.remote)
        return self.git('rev-parse', 'HEAD', cwd=self.remote)

    def launch(self, source_version, resolved, *, trigger=None, source=None,
               status='Success', instance_id='i-fixture', create_error=None):
        self.log.unlink(missing_ok=True)
        env = dict(self.env, CODEBUILD_SOURCE_REPO_URL=source or self.remote.as_uri(),
                   CODEBUILD_SOURCE_VERSION=source_version, SSM_STATUS=status,
                   STUB_INSTANCE_ID=instance_id)
        if create_error is not None:
            env[create_error] = '1'
        if trigger is not None:
            env['CODEBUILD_WEBHOOK_TRIGGER'] = trigger
        if resolved is not None:
            env['CODEBUILD_RESOLVED_SOURCE_VERSION'] = resolved
        return self.run_command(['bash', str(LAUNCHER), 'ami-fixture', 'c6g.2xlarge',
                                 'fixture-image', './tests/ci/run_fips_tests.sh'], self.root, env=env)

    def aws_calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def assert_resources(self, version, instance_id='i-fixture'):
        calls = self.aws_calls()
        doc_name = f'c6g_run_fips_tests_ssm_document_{version}_{instance_id}'
        instance_call, = (call for call in calls if call[:2] == ['ec2', 'run-instances'])
        tags = instance_call[instance_call.index('--tag-specifications') + 1]
        self.assertIn(f'{{Key="Name",Value="ec2-test-{version}"}}', tags)
        self.assertIn(f'{{Key="ec-framework-commit-tag",Value="{version}"}}', tags)
        self.assertIn(['ssm', 'create-document', '--content', f'file://{DOCUMENT}', '--name',
                       doc_name, '--document-type', 'Command', '--document-format', 'YAML'], calls)
        send_call, = (call for call in calls if call[:2] == ['ssm', 'send-command'])
        self.assertEqual(send_call[send_call.index('--document-name') + 1], doc_name)
        self.assertEqual(calls[-2:], [['ec2', 'terminate-instances', '--instance-ids', instance_id],
                                     ['ssm', 'delete-document', '--name', doc_name]])
        return tags

    def checkout(self):
        document = (self.root / DOCUMENT).read_text()
        worker = dedent(document.split('        - |\n', 1)[1])
        syntax = self.run_command(['bash', '-n', '-c', worker], self.root)
        self.assertEqual(syntax.returncode, 0, syntax.stdout)
        source = next(line for line in worker.splitlines() if line.startswith('export SOURCE='))
        # Do not run worker provisioning, shutdown, or Docker commands.
        checkout = worker[worker.index('# Fetch the S3 archive'):worker.index('# install docker')]
        script = f'set -e\n{source}\n{checkout}\necho checkout-complete\n'
        workdir = Path(tempfile.mkdtemp(dir=self.root))
        return self.run_command(['bash', '-c', script], workdir), workdir

    def assert_pinned_checkout(self, commit, contents='CodeBuild snapshot'):
        result, workdir = self.checkout()
        self.assertEqual(result.returncode, 0, result.stdout)
        repo = workdir / 'aws-lc-pr'
        self.assertEqual(self.git('rev-parse', 'HEAD', cwd=repo), commit)
        self.assertEqual(self.git('rev-parse', '--abbrev-ref', 'HEAD', cwd=repo), 'HEAD')
        self.assertEqual(self.git('for-each-ref', cwd=repo), '')
        self.assertEqual((repo / 'fixture.txt').read_text(), contents)

    def test_git_sources_without_relying_on_webhook(self):
        for event, version, trigger in (
            ('push', 'refs/heads/main', 'branch/main'),
            ('pr', 'pr/3892', 'pr/3892'),
            ('manual', 'refs/heads/pr', None),
            ('batch retry', self.expected, None),
        ):
            with self.subTest(event=event):
                instance_id = f'i-fixture-{event.replace(" ", "-")}'
                result = self.launch(version, self.expected, trigger=trigger, instance_id=instance_id)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assert_resources(self.expected, instance_id)
                self.assert_pinned_checkout(self.expected)

    def test_pr_only_snapshot_is_fetched_exactly(self):
        self.git('checkout', '--detach', self.expected, cwd=self.remote)
        contents = 'PR-only CodeBuild snapshot'
        snapshot = self.commit(contents)
        newer_tip = self.commit('New tip of the PR-only ref')
        pr_ref = 'refs/pull/3892/head'
        self.git('update-ref', pr_ref, newer_tip, cwd=self.remote)
        self.git('checkout', 'main', cwd=self.remote)
        containing_refs = self.git('for-each-ref', '--contains', snapshot,
                                   '--format=%(refname)', cwd=self.remote)
        self.assertEqual(containing_refs, pr_ref)

        result = self.launch('pr/3892', snapshot)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_resources(snapshot)
        self.assert_pinned_checkout(snapshot, contents)

    def test_document_collision_cleans_up_only_the_instance(self):
        result = self.launch(self.expected, self.expected, create_error='SSM_CREATE_ERROR')
        self.assertEqual(result.returncode, 254, result.stdout)
        self.assertIn('DocumentAlreadyExists', result.stdout)
        calls = self.aws_calls()
        self.assertEqual([call[:2] for call in calls], [
            ['sts', 'get-caller-identity'], ['ec2', 'run-instances'],
            ['ssm', 'describe-instance-information'], ['ssm', 'create-document'],
            ['ec2', 'terminate-instances'],
        ])
        self.assertEqual(calls[-1], ['ec2', 'terminate-instances', '--instance-ids', 'i-fixture'])

    def test_create_instance_failure_has_no_cleanup(self):
        self.env.update(instance_id='i-not-owned', ssm_doc_name='not-owned')
        result = self.launch(self.expected, self.expected, create_error='EC2_CREATE_ERROR')
        self.assertEqual(result.returncode, 254, result.stdout)
        self.assertEqual([call[:2] for call in self.aws_calls()], [
            ['sts', 'get-caller-identity'], ['ec2', 'run-instances'],
        ])

    def test_ref_strings_are_not_interpolated(self):
        version = 'refs/heads/fixture,$(false)&'
        trigger = 'branch/fixture","$(false)&'
        result = self.launch(version, self.expected.upper(), trigger=trigger)
        self.assertEqual(result.returncode, 0, result.stdout)
        rendered = (self.root / DOCUMENT).read_text()
        tags = self.assert_resources(self.expected)
        for value in (version, trigger):
            self.assertNotIn(value, rendered)
            self.assertNotIn(value, tags)
        self.assert_pinned_checkout(self.expected)

    def test_invalid_resolved_sha_fails_before_any_aws_call(self):
        for resolved in (None, '', self.expected[:39], self.expected + 'a', 'g' * 40,
                         'refs/pull/3892/head', self.expected + '\n', '$(false),&'):
            with self.subTest(resolved=resolved):
                result = self.launch(self.expected, resolved, trigger='pr/3892')
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn('CODEBUILD_RESOLVED_SOURCE_VERSION must be a full 40-hex', result.stdout)
                self.assertFalse(self.log.exists())
                self.assertFalse((self.root / DOCUMENT).exists())

    def test_unavailable_commit_does_not_fall_back(self):
        unavailable = 'f' * 40
        result = self.launch('pr/3892', unavailable, trigger='pr/3892', status='Failed')
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn('SSM command failed!', result.stdout)
        self.assert_resources(unavailable)
        result, workdir = self.checkout()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn(f'Unable to fetch CodeBuild source commit {unavailable}', result.stdout)
        self.assertNotIn('checkout-complete', result.stdout)
        self.assertFalse((workdir / 'aws-lc-pr/fixture.txt').exists())

    def test_mismatched_head_is_rejected(self):
        result = self.launch('pr/3892', self.expected)
        self.assertEqual(result.returncode, 0, result.stdout)
        real_git = shlex.quote(shutil.which('git'))
        self.stub('git', f'''if [ "$*" = 'checkout --detach FETCH_HEAD' ]; then
    {real_git} fetch --no-tags origin refs/heads/main || exit 1
fi
exec {real_git} "$@"''')
        result, workdir = self.checkout()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertEqual(self.git('rev-parse', 'HEAD', cwd=workdir / 'aws-lc-pr'), self.default_tip)
        self.assertIn(f'Expected CodeBuild source commit {self.expected}, got {self.default_tip}', result.stdout)
        self.assertNotIn('checkout-complete', result.stdout)

    def test_s3_archive_without_resolved_sha(self):
        result = self.launch('archive-version', None, source='aws-lc-codebuild/artifacts/source.zip')
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_resources('archive-version')
        result, workdir = self.checkout()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(self.aws_calls()[-1], ['s3api', 'get-object', '--bucket', 'aws-lc-codebuild',
                                               '--key', 'artifacts/source.zip', 'aws-lc-pr.zip'])
        self.assertEqual((workdir / 'archive.txt').read_text(), 'source from S3')
        self.assertFalse((workdir / 'aws-lc-pr').exists())


if __name__ == '__main__':
    unittest.main()
