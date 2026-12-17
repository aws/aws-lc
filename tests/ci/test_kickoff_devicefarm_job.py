# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().with_name('kickoff_devicefarm_job.sh')
RUNNER = Path('android/AWSLCAndroidTestRunner')
APK_DIR = RUNNER / 'app/build/outputs/apk'
LEGACY_PREFIX = 'arn:aws:devicefarm:us-west-2:620771051181'
LEGACY_PROJECT_ID = 'd1e78543-a776-49c5-9452-9a2b3448b728'
LEGACY_PROJECT = f'{LEGACY_PREFIX}:project:{LEGACY_PROJECT_ID}'
LEGACY_POOLS = {
    'false': f'{LEGACY_PREFIX}:devicepool:{LEGACY_PROJECT_ID}/4e72604c-86eb-41b6-9383-7797c04328b4',
    'true': f'{LEGACY_PREFIX}:devicepool:{LEGACY_PROJECT_ID}/4726586b-cdbc-4dc0-98a5-38e7448e3691',
}
CUSTOM_PROJECT = 'arn:aws:devicefarm:us-west-2:123456789012:project/custom'
CUSTOM_POOL = 'arn:aws:devicefarm:us-west-2:123456789012:devicepool:custom/pool'
MATRIX = (
    ('false', 'false', 'false', 'awslc_static_dbg', ()),
    ('false', 'true', 'false', 'awslc_static_rel', ('-PRelease',)),
    ('false', 'false', 'true', 'awslc_shared_dbg', ('-PShared',)),
    ('false', 'true', 'true', 'awslc_shared_rel', ('-PRelease', '-PShared')),
    ('true', 'true', 'false', 'awslc_fips', ('-PFIPS',)),
    ('true', 'true', 'true', 'awslc_fips', ('-PFIPS', '-PShared')),
)
STUB = '''
import json
import os
from pathlib import Path
import sys

program = sys.argv[1]
keys = ('AWS_REGION', 'ANDROID_TEST_NAME', 'ANDROID_APK', 'ANDROID_TEST_APK',
        'DEVICEFARM_PROJECT', 'DEVICEFARM_DEVICE_POOL', 'DEVICEFARM_PROJECT_NAME',
        'DEVICEFARM_DEVICE_POOL_NAME')
with open(os.environ['STUB_LOG'], 'a') as log:
    print(json.dumps({'program': program, 'argv': sys.argv[2:],
                      'env': {key: os.environ.get(key) for key in keys}}), file=log)
if program.startswith('gradlew'):
    status = int(os.environ.get('GRADLE_STATUS', '0'))
    if not status:
        for apk in Path(os.environ['STUB_APKS']).read_text().splitlines():
            path = Path(apk)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b'fake APK')
    sys.exit(status)
sys.exit(int(os.environ.get('PYTHON_STATUS', '0')))
'''


def apk_paths(tag):
    return APK_DIR / 'debug' / f'{tag}.apk', APK_DIR / 'androidTest/debug' / f'{tag}-androidTest.apk'


class KickoffDeviceFarmJobTest(unittest.TestCase):
    def fixture(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        ci = root / 'tests/ci'
        (ci / RUNNER / 'app/src/main/cpp').mkdir(parents=True)
        (root / 'util').mkdir()
        (root / 'bin').mkdir()
        for path in ('util/godeps.go', 'go.mod', 'go.sum'):
            (root / path).write_text(path)
        launcher = '#!/bin/sh\nexec {} -c {} "${{0##*/}}" "$@"\n'.format(
            shlex.quote(sys.executable), shlex.quote(STUB))
        for path in (ci / RUNNER / 'gradlew', ci / RUNNER / 'gradlew-modern', root / 'bin/python3'):
            path.write_text(launcher)
            path.chmod(0o755)
        return ci

    def run_wrapper(self, ci, *args, tag='awslc_static_dbg', env=None):
        root = ci.parent.parent
        log = root / 'commands.jsonl'
        if log.exists():
            log.unlink()
        apk_list = root / 'expected-apks.txt'
        apk_list.write_text('\n'.join(str(ci / path) for path in apk_paths(tag)))
        settings = {'PATH': os.pathsep.join((str(root / 'bin'), os.defpath)), 'HOME': str(root),
                    'STUB_LOG': str(log), 'STUB_APKS': str(apk_list)}
        settings.update(env or {})
        result = subprocess.run(['bash', str(SCRIPT), *args], cwd=ci, env=settings,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=10)
        calls = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        return result, calls

    def assert_programs(self, calls, *programs):
        self.assertEqual([call['program'] for call in calls], list(programs))

    def assert_gradle(self, call, properties):
        self.assertEqual(call['argv'], ['assembleDebug', 'assembleAndroidTest', *properties, '--offline'])

    def assert_run(self, call, tag):
        self.assertEqual(call['argv'][:2], ['-u', './devicefarm_job.py'])
        apk, test_apk = apk_paths(tag)
        self.assertEqual(call['env']['ANDROID_APK'], str(apk))
        self.assertEqual(call['env']['ANDROID_TEST_APK'], str(test_apk))

    def assert_arns(self, call, project, pool):
        self.assertEqual(call['env']['DEVICEFARM_PROJECT'], project)
        self.assertEqual(call['env']['DEVICEFARM_DEVICE_POOL'], pool)
        self.assertFalse(call['env']['DEVICEFARM_PROJECT_NAME'])
        self.assertFalse(call['env']['DEVICEFARM_DEVICE_POOL_NAME'])

    def assert_names(self, call, project, pool):
        self.assertEqual(call['env']['DEVICEFARM_PROJECT_NAME'], project)
        self.assertEqual(call['env']['DEVICEFARM_DEVICE_POOL_NAME'], pool)
        self.assertFalse(call['env']['DEVICEFARM_PROJECT'])
        self.assertFalse(call['env']['DEVICEFARM_DEVICE_POOL'])

    def test_legacy_codebuild_matrix(self):
        for fips, release, shared, tag, properties in MATRIX:
            with self.subTest(fips=fips, release=release, shared=shared):
                ci = self.fixture()
                args = ['--fips', fips, '--shared', shared]
                if fips == 'false':  # The FIPS buildspecs omit --release.
                    args += ['--release', release]
                result, calls = self.run_wrapper(
                    ci, '--action', 'start-job', '--test-name', 'CodeBuild test pr/42 deadbeef', *args, tag=tag)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assert_programs(calls, 'gradlew', 'python3')
                self.assert_gradle(calls[0], properties)
                self.assert_run(calls[1], tag)
                self.assert_arns(calls[1], LEGACY_PROJECT, LEGACY_POOLS[fips])
                self.assertEqual(calls[1]['env']['ANDROID_TEST_NAME'], 'CodeBuild test pr/42 deadbeef')
                self.assertEqual(calls[1]['env']['AWS_REGION'], 'us-west-2')
                python_args = calls[1]['argv'][2:]
                self.assertNotIn('--resumable', python_args)
                if python_args:  # No arguments also selects legacy timeouts.
                    self.assertEqual(python_args[0], 'start')
                    self.assertIn('--legacy-timeouts', python_args)
                if fips == 'true' and shared == 'false':
                    cpp = ci / RUNNER / 'app/src/main/cpp'
                    for path in ('util/godeps.go', 'go.mod', 'go.sum'):
                        self.assertEqual((cpp / path).read_text(), path)

    def test_github_actions_matrix_build_then_run(self):
        for fips, release, shared, tag, properties in MATRIX:
            with self.subTest(fips=fips, release=release, shared=shared):
                ci = self.fixture()
                args = ('--fips', fips, '--release', release, '--shared', shared)
                result, calls = self.run_wrapper(ci, '--action', 'build', *args, tag=tag)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assert_programs(calls, 'gradlew-modern')
                self.assert_gradle(calls[0], properties)
                for apk in apk_paths(tag):
                    self.assertTrue((ci / apk).is_file())

                result, calls = self.run_wrapper(ci, '--action', 'run-job', *args,
                                                 '--max-wait-minutes', '50', '--resumable', tag=tag)
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assert_programs(calls, 'python3')
                self.assert_run(calls[0], tag)
                self.assert_names(calls[0], 'aws-lc-ci', 'android-fips' if fips == 'true' else 'android')
                python_args = calls[0]['argv'][2:]
                self.assertEqual(python_args[0], 'start')
                self.assertIn('--resumable', python_args)
                self.assertEqual(python_args[python_args.index('--max-wait-minutes') + 1], '50')
                self.assertNotIn('--legacy-timeouts', python_args)

    def test_arn_env_overrides_legacy_defaults(self):
        ci = self.fixture()
        result, calls = self.run_wrapper(ci, '--action', 'start-job', env={
            'DEVICEFARM_PROJECT': CUSTOM_PROJECT, 'DEVICEFARM_DEVICE_POOL': CUSTOM_POOL,
            'AWS_REGION': 'us-east-1', 'ANDROID_TEST_NAME': '',
        })
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls, 'gradlew', 'python3')
        self.assert_arns(calls[1], CUSTOM_PROJECT, CUSTOM_POOL)
        self.assertEqual(calls[1]['env']['AWS_REGION'], 'us-east-1')
        self.assertEqual(calls[1]['env']['ANDROID_TEST_NAME'], 'AWS-LC Android Test')

    def test_arn_cli_overrides_both_environment_families(self):
        ci = self.fixture()
        result, calls = self.run_wrapper(
            ci, '--action', 'start-job', '--devicefarm-project-arn', CUSTOM_PROJECT,
            '--devicefarm-device-pool-arn', CUSTOM_POOL, env={
                'DEVICEFARM_PROJECT': LEGACY_PROJECT, 'DEVICEFARM_DEVICE_POOL': LEGACY_POOLS['false'],
                'DEVICEFARM_PROJECT_NAME': 'env-project', 'DEVICEFARM_DEVICE_POOL_NAME': 'env-pool',
            })
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls, 'gradlew', 'python3')
        self.assert_arns(calls[1], CUSTOM_PROJECT, CUSTOM_POOL)

    def test_name_cli_overrides_both_environment_families(self):
        ci = self.fixture()
        result, calls = self.run_wrapper(
            ci, '--action', 'start-job', '--devicefarm-project-name', 'cli-project',
            '--devicefarm-device-pool-name', 'cli-pool', env={
                'DEVICEFARM_PROJECT': CUSTOM_PROJECT, 'DEVICEFARM_DEVICE_POOL': CUSTOM_POOL,
                'DEVICEFARM_PROJECT_NAME': 'env-project', 'DEVICEFARM_DEVICE_POOL_NAME': 'env-pool',
            })
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls, 'gradlew', 'python3')
        self.assert_names(calls[1], 'cli-project', 'cli-pool')

    def test_pool_override_keeps_project_setting(self):
        ci = self.fixture()
        result, calls = self.run_wrapper(
            ci, '--action', 'start-job', '--devicefarm-device-pool-name', 'cli-pool', env={
                'DEVICEFARM_PROJECT': CUSTOM_PROJECT, 'DEVICEFARM_DEVICE_POOL': CUSTOM_POOL,
            })
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls, 'gradlew', 'python3')
        self.assertEqual(calls[1]['env']['DEVICEFARM_PROJECT'], CUSTOM_PROJECT)
        self.assertEqual(calls[1]['env']['DEVICEFARM_DEVICE_POOL_NAME'], 'cli-pool')
        self.assertFalse(calls[1]['env']['DEVICEFARM_DEVICE_POOL'])

    def test_name_env_can_select_named_resources_for_start_job(self):
        ci = self.fixture()
        result, calls = self.run_wrapper(ci, '--action', 'start-job', env={
            'DEVICEFARM_PROJECT_NAME': 'env-project', 'DEVICEFARM_DEVICE_POOL_NAME': 'env-pool',
        })
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls, 'gradlew', 'python3')
        self.assert_names(calls[1], 'env-project', 'env-pool')

    def test_run_job_uses_explicit_arns_without_requesting_resume(self):
        ci = self.fixture()
        for apk in apk_paths('awslc_static_dbg'):
            path = ci / apk
            path.parent.mkdir(parents=True)
            path.write_bytes(b'fake APK')
        result, calls = self.run_wrapper(
            ci, '--action', 'run-job', '--devicefarm-project-arn', CUSTOM_PROJECT,
            '--devicefarm-device-pool-arn', CUSTOM_POOL)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls, 'python3')
        self.assert_run(calls[0], 'awslc_static_dbg')
        self.assert_arns(calls[0], CUSTOM_PROJECT, CUSTOM_POOL)
        self.assertNotIn('--resumable', calls[0]['argv'])
        self.assertNotIn('--legacy-timeouts', calls[0]['argv'])

    def test_argument_errors_and_help_do_not_invoke_tools(self):
        ci = self.fixture()
        for args in ((), ('--action',), ('--action', 'invalid'), ('--unknown',)):
            with self.subTest(args=args):
                result, calls = self.run_wrapper(ci, *args)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assert_programs(calls)
        result, calls = self.run_wrapper(ci, '--help')
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assert_programs(calls)

    def test_failed_legacy_build_never_starts_python(self):
        result, calls = self.run_wrapper(self.fixture(), '--action', 'start-job', env={'GRADLE_STATUS': '17'})
        self.assertEqual(result.returncode, 17, result.stdout)
        self.assert_programs(calls, 'gradlew')

    def test_driver_failure_propagates_from_legacy_wrapper(self):
        result, calls = self.run_wrapper(self.fixture(), '--action', 'start-job', env={'PYTHON_STATUS': '19'})
        self.assertEqual(result.returncode, 19, result.stdout)
        self.assert_programs(calls, 'gradlew', 'python3')


if __name__ == '__main__':
    unittest.main()
