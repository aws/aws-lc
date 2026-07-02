# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest


RUNNER = Path(__file__).resolve().parent / 'integration/run_libgit2_integration.sh'
PATCH_DIR = RUNNER.parent / 'libgit2_patch'
UPSTREAM = 'https://github.com/libgit2/libgit2.git'
PIN = 'v1.9.4'
BITBUCKET_PATCH = '0003-Skip-unavailable-Bitbucket-fixtures.patch'
STUB = '''
import json
import os
from pathlib import Path
import shutil
import sys

command = Path(sys.argv[1]).name
args = sys.argv[2:]
with open(os.environ['STUB_LOG'], 'a') as log:
    print(json.dumps([os.getcwd(), command, *args]), file=log)
if command == 'git':
    if args[0] == 'init':
        Path(args[1]).mkdir()
    elif args[2] == 'fetch':
        sys.exit(int(os.environ.get('FETCH_STATUS', 0)))
elif command == 'aws_lc_build':
    shutil.copy2(Path(os.environ['PATH']) / 'check-linkage.sh', args[1])
elif command == 'nm':
    print('awslc_version_string')
elif command == 'timeout':
    sys.exit(int(os.environ.get('TIMEOUT_STATUS', 0)))
'''


class Libgit2RunnerTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.src = self.root / 'aws-lc'
        self.scratch = self.root / 'LIBGIT2_SCRATCH'
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        self.log = self.root / 'commands.jsonl'
        self.env = {'PATH': str(self.bin), 'STUB_LOG': str(self.log)}
        setup = self.src / 'tests/ci/common_posix_setup.sh'
        setup.parent.mkdir(parents=True)
        setup.write_text('SRC_ROOT=$PWD\nSYS_ROOT=${PWD%/*}\n: > "$SRC_ROOT/setup-ran"\n'
                         'aws_lc_build() { command aws_lc_build "$@"; }\n')

        # Keep PATH isolated so that no real fetch, build, or online test can run.
        for command in ('cp', 'dirname', 'find', 'grep', 'ls', 'mkdir', 'rm', 'sort'):
            (self.bin / command).symlink_to(shutil.which(command))
        for command in ('git', 'patch', 'aws_lc_build', 'cmake', 'ctest',
                        'check-linkage.sh', 'nm', 'timeout'):
            path = self.bin / command
            path.write_text('#!/bin/sh\nexec {} -c {} "$0" "$@"\n'.format(
                shlex.quote(sys.executable), shlex.quote(STUB)))
            path.chmod(0o755)

    def run_runner(self, *args, status=0, **env):
        result = subprocess.run([shutil.which('bash'), str(RUNNER), *args], cwd=self.src,
                                env=dict(self.env, **env), stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, timeout=20)
        self.assertEqual(result.returncode, status, result.stdout)
        return result.stdout

    def calls(self, *commands):
        if not self.log.exists():
            return []
        return [call for call in map(json.loads, self.log.read_text().splitlines())
                if not commands or call[1] in commands]

    def fetch_calls(self, ref):
        source = str(self.scratch / 'libgit2')
        return [[str(self.scratch), 'git', 'init', source],
                [str(self.scratch), 'git', '-C', source, 'fetch', '--depth', '1', '--', UPSTREAM, ref]]

    def test_missing_or_empty_ref_exits_before_setup(self):
        for args in ((), ('',)):
            with self.subTest(args=args):
                self.assertIn('<libgit2-git-ref>', self.run_runner(*args, status=1))
                self.assertFalse((self.src / 'setup-ran').exists())
                self.assertFalse(self.scratch.exists())
                self.assertFalse(self.log.exists())

    def test_fetch_failure_stops_before_checkout_or_build(self):
        self.run_runner('missing-ref', status=128, FETCH_STATUS='128')
        self.assertEqual(self.calls(), self.fetch_calls('missing-ref'))

    def test_pinned_checkout_and_both_linkage_modes(self):
        self.run_runner(PIN)
        source = str(self.scratch / 'libgit2')
        build = str(self.scratch / 'libgit2-build')
        binary = str(self.scratch / 'libgit2-install/bin/git2')
        awslc_install = str(self.scratch / 'aws-lc-install')
        self.assertEqual(self.calls('git'), self.fetch_calls(PIN) + [
            [str(self.scratch), 'git', '-C', source, 'checkout', '--detach', 'FETCH_HEAD'],
        ])
        self.assertEqual(self.calls('patch'), [
            [source, 'patch', '-p1', '--quiet', '-i', str(PATCH_DIR / name)]
            for name in ('0001-Support-for-AWS-LC.patch', '0002-Adapt-NTLM-DES-for-FIPS-4.patch',
                         BITBUCKET_PATCH)
        ])
        self.assertEqual([call[-1] for call in self.calls('aws_lc_build')],
                         ['-DBUILD_SHARED_LIBS=1', '-DBUILD_SHARED_LIBS=0'])

        offline = [build, 'ctest', '--extra-verbose', '-R', '^(offline|invasive|util)$']
        online = [build, 'timeout', '--kill-after=60s', '1200s', build + '/libgit2_tests',
                  '-v', '-sonline', '-xonline::customcert', '-xonline::badssl']
        calls = self.calls('cmake', 'check-linkage.sh', 'nm', 'ctest', 'timeout')
        for offset, shared, static, linkage in (
            (0, 'ON', 'OFF', [source, 'check-linkage.sh', binary, 'crypto']),
            (5, 'OFF', 'ON', [source, 'nm', '--defined-only', binary]),
        ):
            configure, install, check, local, tls = calls[offset:offset + 5]
            self.assertEqual(configure[:4], [source, 'cmake', '-B', build])
            for option in (f'-DBUILD_SHARED_LIBS={shared}', f'-DLINK_WITH_STATIC_LIBRARIES={static}',
                           '-DBUILD_TESTS=1', '-DUSE_HTTPS=OpenSSL', '-DUSE_AUTH_NTLM=builtin',
                           f'-DOPENSSL_ROOT_DIR={awslc_install}'):
                self.assertIn(option, configure)
            self.assertEqual(install, [source, 'cmake', '--build', build, '--target', 'install'])
            self.assertEqual([check, local, tls], [linkage, offline, online])
        self.assertEqual(len(calls), 10)

    def test_bitbucket_patch_skips_only_three_clone_cases(self):
        # Context from v1.9.4 with synthetic credentials. Apply the real patch,
        # not the runner's patch stub, and reject fuzzy hunk matches.
        credentials = ('\tgit_credential_userpass_payload user_pass = {\n'
                       '\t\t"fixture", "fixture"\n\t};\n\n')
        callbacks = ('\tg_options.fetch_opts.callbacks.credentials = git_credential_userpass;\n'
                     '\tg_options.fetch_opts.callbacks.payload = &user_pass;\n\n')
        cases = {
            'credentials_via_custom_headers': (
                '\tgit_str auth = GIT_STR_INIT;\n\n',
                '\tcl_git_pass(git_str_puts(&auth, "Authorization: Basic "));\n'
                '\tcl_git_pass(git_str_encode_base64(&auth, creds, strlen(creds)));\n'
                '\tg_options.fetch_opts.custom_headers.count = 1;\n'
                '\tg_options.fetch_opts.custom_headers.strings = &auth.ptr;\n'),
            'bitbucket_style': (
                credentials,
                callbacks + '\tcl_git_pass(git_clone(&g_repo, BB_REPO_URL, "./foo", &g_options));\n'),
            'bitbucket_uses_creds_in_url': (
                credentials,
                callbacks + '\t/*\n'
                '\t * Correct user and pass are in the URL; the (incorrect) creds in\n'
                '\t * the `git_credential_userpass_payload` should be ignored.\n\t */\n'),
            'bitbucket_falls_back_to_specified_creds': (credentials, callbacks + '\tcl_skip();\n'),
            'certificate_valid': ('', '\tcl_git_pass(clone_with_valid_certificate());\n'),
            'certificate_invalid': ('', '\tcl_git_fail_with(GIT_ECERTIFICATE, clone_with_rejection());\n'),
        }

        def contents(skipped):
            return ''.join(
                f'void test_online_clone__{name}(void)\n{{\n{prefix}'
                + ('\tcl_skip();\n\n' if name in skipped else '') + body + '}\n\n'
                for name, (prefix, body) in cases.items())

        clone_file = self.root / 'tests/libgit2/online/clone.c'
        clone_file.parent.mkdir(parents=True)
        clone_file.write_text(contents(()))
        result = subprocess.run(
            ['patch', '-t', '-F', '0', '-p1', '-i', str(PATCH_DIR / BITBUCKET_PATCH)],
            cwd=self.root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=10)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual(clone_file.read_text(), contents({
            'credentials_via_custom_headers', 'bitbucket_style', 'bitbucket_uses_creds_in_url',
        }))

    def test_online_timeout_fails_the_job(self):
        self.run_runner(PIN, status=124, TIMEOUT_STATUS='124')
        self.assertEqual(len(self.calls('timeout')), 1)
        self.assertFalse(self.calls('nm'), 'static phase ran after the shared online suite timed out')


if __name__ == '__main__':
    unittest.main()
