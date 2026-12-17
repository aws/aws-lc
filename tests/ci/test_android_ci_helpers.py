# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest


CI_DIR = Path(__file__).resolve().parent
DOCKER_RUN = CI_DIR.parents[1] / '.github/actions/codebuild-docker-run/codebuild-docker-run.sh'
ANDROID_RUNNER = CI_DIR / 'android/AWSLCAndroidTestRunner'
WRAPPER_DIR = Path('gradle/wrapper')
SESSION_ENV = {
    'AWS_ACCESS_KEY_ID', 'AWS_SECRET_ACCESS_KEY', 'AWS_SESSION_TOKEN',
    'AWS_CONTAINER_CREDENTIALS_RELATIVE_URI', 'ECS_CONTAINER_METADATA_URI_V4',
}
DOCKER_STUB = '''
import json
import os
import sys

with open(os.environ['STUB_LOG'], 'w') as log:
    json.dump({'argv': sys.argv[2:], 'run': os.environ.get('INPUT_RUN')}, log)
'''
JAVA_STUB = '''
import hashlib
import json
import os
from pathlib import Path
import sys

args = sys.argv[2:]
jar = Path(args[args.index('-classpath') + 1])
with open(os.environ['STUB_LOG'], 'w') as log:
    json.dump({'argv': args, 'java': sys.argv[1],
               'jar_sha256': hashlib.sha256(jar.read_bytes()).hexdigest(),
               'properties': jar.with_suffix('.properties').read_text()}, log)
sys.exit(int(os.environ['JAVA_STUB_STATUS']))
'''


def option_values(argv, *options):
    values = []
    for index, arg in enumerate(argv):
        name, equals, value = arg.partition('=')
        if name in options:
            values.append(value if equals else argv[index + 1])
    return values


def distribution_url(properties):
    return next(line.partition('=')[2] for line in properties.splitlines()
                if line.startswith('distributionUrl='))


class OfflineHelperTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.bin = self.root / 'bin'
        self.bin.mkdir()
        self.log = self.root / 'invocation.json'
        self.env = {
            'PATH': os.pathsep.join((str(self.bin), os.defpath)),
            'HOME': str(self.root),
            'STUB_LOG': str(self.log),
        }

    def stub(self, executable, body):
        executable.parent.mkdir(parents=True, exist_ok=True)
        executable.write_text('#!/bin/sh\nexec {} -c {} "$0" "$@"\n'.format(
            shlex.quote(sys.executable), shlex.quote(body)))
        executable.chmod(0o755)

    def invoke(self, script, *args, env):
        if self.log.exists():
            self.log.unlink()
        return subprocess.run([str(script), *args], cwd=self.root, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=10)


class CodeBuildDockerRunTest(OfflineHelperTest):
    def test_android_credential_forwarding(self):
        self.stub(self.bin / 'docker', DOCKER_STUB)
        workspace = self.root / 'workspace'
        workspace.mkdir()
        script = 'cd tests/ci\nprintf "%s\\n" "build Android APKs"'
        image = 'example.invalid/aws-lc/android:test'
        env = dict(self.env, **{name: 'synthetic' for name in SESSION_ENV})
        env.update(GITHUB_WORKSPACE=str(workspace), INPUT_RUN=script, INPUT_IMAGE=image,
                   INPUT_SHELL='bash', INPUT_OPTIONS='', INPUT_ENV='', INPUT_IPV6='false', INPUT_USER='')
        for event, requested, expected in (
            ('pull_request', 'true', set()),
            ('pull_request_target', 'false', set()),
            ('pull_request_target', 'true', SESSION_ENV),
        ):
            with self.subTest(event=event, with_credentials=requested):
                result = self.invoke(DOCKER_RUN, env=dict(env, GITHUB_EVENT_NAME=event,
                                                         INPUT_WITH_CREDENTIALS=requested))
                self.assertEqual(result.returncode, 0, result.stdout)
                call = json.loads(self.log.read_text())
                args = call['argv']
                self.assertEqual(args[0], 'run')
                self.assertIn(image, args)
                self.assertFalse(any('docker.sock' in arg for arg in args), args)
                self.assertIn(f'{workspace}:{workspace}', option_values(args, '-v', '--volume'))
                self.assertEqual(option_values(args, '-w', '--workdir'), [str(workspace)])
                self.assertEqual(option_values(args, '--entrypoint'), ['bash'])
                forwarded = option_values(args, '-e', '--env')
                # Region and proxy settings are not credentials, even on a build without credentials.
                self.assertCountEqual(forwarded, ['AWS_DEFAULT_REGION', 'AWS_REGION', 'GOPROXY',
                                                  'INPUT_RUN', *expected])
                self.assertEqual(call['run'], script)
                command, = option_values(args, '-c')
                self.assertIn(script, command)


class ModernGradleLauncherTest(OfflineHelperTest):
    def setUp(self):
        super().setUp()
        self.runner = self.root / 'Android project'
        self.scratch = self.root / 'Gradle scratch'
        self.scratch.mkdir()
        self.env['TMPDIR'] = str(self.scratch)
        for relative_path in (
            'gradlew-modern', 'gradlew', 'settings-modern.gradle', WRAPPER_DIR / 'gradle-wrapper.jar',
            WRAPPER_DIR / 'gradle-wrapper.properties', WRAPPER_DIR / 'gradle-modern.properties',
        ):
            path = self.runner / relative_path
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ANDROID_RUNNER / relative_path, path)
        self.legacy_properties = self.runner / WRAPPER_DIR / 'gradle-wrapper.properties'
        self.legacy_before = self.legacy_properties.read_bytes()
        self.java_home = self.root / 'Fake JDK'
        self.home_java = self.java_home / 'bin/java'
        self.path_java = self.bin / 'java'
        self.stub(self.home_java, JAVA_STUB)
        self.stub(self.path_java, JAVA_STUB)

    def assert_launcher(self, *, use_java_home, java_status):
        env = dict(self.env, JAVA_STUB_STATUS=str(java_status))
        if use_java_home:
            env['JAVA_HOME'] = str(self.java_home)
        flags = ['assembleDebug', 'assembleAndroidTest', '-PFIPS', '-PRelease', '-PShared',
                 '--offline', '-Pexample=two words']
        result = self.invoke(self.runner / 'gradlew-modern', *flags, env=env)
        self.assertEqual(result.returncode, java_status, result.stdout)
        call = json.loads(self.log.read_text())
        self.assertEqual(Path(call['java']), self.home_java if use_java_home else self.path_java)
        args = call['argv']
        jar, = map(Path, option_values(args, '-classpath'))
        self.assertIn(self.scratch, jar.parents)
        self.assertEqual(call['jar_sha256'], hashlib.sha256(
            (self.runner / WRAPPER_DIR / 'gradle-wrapper.jar').read_bytes()).hexdigest())
        self.assertEqual(distribution_url(call['properties']), r'file\:/opt/gradle-7.6.4-all.zip')
        self.assertEqual(self.legacy_properties.read_bytes(), self.legacy_before)
        self.assertEqual(distribution_url(self.legacy_before.decode()), r'file\:/opt/gradle-5.6.4-all.zip')
        gradle_args = args[args.index('org.gradle.wrapper.GradleWrapperMain') + 1:]
        self.assertEqual(option_values(gradle_args, '--project-dir'), [str(self.runner)])
        self.assertEqual(option_values(gradle_args, '--settings-file'), [str(self.runner / 'settings-modern.gradle')])
        self.assertEqual(gradle_args[-len(flags):], flags)
        self.assertEqual(list(self.scratch.iterdir()), [])

    def test_java_home_takes_precedence_over_path(self):
        self.assert_launcher(use_java_home=True, java_status=0)

    def test_java_on_path_is_used_when_java_home_is_unset(self):
        self.assert_launcher(use_java_home=False, java_status=0)

    def test_java_failure_propagates_and_removes_scratch_wrapper(self):
        self.assert_launcher(use_java_home=False, java_status=19)


if __name__ == '__main__':
    unittest.main()
