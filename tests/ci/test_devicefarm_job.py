# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

import contextlib
import datetime
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
import tempfile
from types import ModuleType, SimpleNamespace
import unittest
from unittest import mock


CI_DIR = Path(__file__).resolve().parent
REGION = 'us-west-2'
ARN_PREFIX = f'arn:aws:devicefarm:{REGION}:123456789012'
PROJECT = f'{ARN_PREFIX}:project:project-id'
POOL = f'{ARN_PREFIX}:devicepool:project-id/pool-id'
RUN = f'{ARN_PREFIX}:run:project-id/run-id'
APP_UPLOAD = f'{ARN_PREFIX}:upload:project-id/app-id'
TEST_UPLOAD = f'{ARN_PREFIX}:upload:project-id/test-id'
ARN_SETTINGS = {'DEVICEFARM_PROJECT': PROJECT, 'DEVICEFARM_DEVICE_POOL': POOL}


class FakeClock:
    def __init__(self):
        self.elapsed = 0

    def monotonic(self):
        return self.elapsed

    def time(self):
        return 1700000000 + self.elapsed

    def sleep(self, seconds):
        self.elapsed += seconds
        if self.elapsed > 2 * 60 * 60:
            raise AssertionError('Device Farm polling did not stop')

    def now(self):
        return datetime.datetime(2024, 1, 1) + datetime.timedelta(seconds=self.elapsed)


class FakeClientError(Exception):
    def __init__(self, code):
        self.response = {'Error': {'Code': code}}
        super().__init__(code)


class DeviceFarmJobTest(unittest.TestCase):
    def setUp(self):
        stack = contextlib.ExitStack()
        self.addCleanup(stack.close)
        work = Path(stack.enter_context(tempfile.TemporaryDirectory()))
        self.state = work / 'devicefarm-run.json'
        app, test = work / 'app.apk', work / 'test.apk'
        app.write_bytes(b'app APK')
        test.write_bytes(b'test APK')
        stack.enter_context(mock.patch.dict(os.environ, {
            'AWS_REGION': REGION, 'ANDROID_TEST_NAME': 'Offline run',
            'ANDROID_APK': str(app), 'ANDROID_TEST_APK': str(test),
            'DEVICEFARM_PROJECT_NAME': 'test-project', 'DEVICEFARM_DEVICE_POOL_NAME': 'test-pool',
        }, clear=True))
        stack.enter_context(mock.patch.object(sys, 'path', [str(CI_DIR), str(CI_DIR / 'cdk'), *sys.path]))
        stack.enter_context(contextlib.redirect_stdout(io.StringIO()))
        stack.enter_context(contextlib.redirect_stderr(io.StringIO()))

        self.clock = FakeClock()
        self.client = mock.Mock(spec=['get_paginator', 'create_upload', 'get_upload',
                                      'schedule_run', 'get_run', 'stop_run'])
        self.projects, self.pools = mock.Mock(), mock.Mock()
        self.projects.paginate.return_value = [
            {'projects': [{'name': 'unrelated', 'arn': 'wrong'}]},
            {'projects': [{'name': 'test-project', 'arn': PROJECT}]},
        ]
        self.pools.paginate.return_value = [
            {'devicePools': []}, {'devicePools': [{'name': 'test-pool', 'arn': POOL}]},
        ]
        paginators = {'list_projects': self.projects, 'list_device_pools': self.pools}
        self.client.get_paginator.side_effect = paginators.__getitem__
        self.client.create_upload.side_effect = self.new_upload
        self.client.get_upload.return_value = {'upload': {'status': 'SUCCEEDED'}}
        self.client.schedule_run.return_value = {'run': {'arn': RUN}}
        self.client.get_run.return_value = {'run': {'status': 'COMPLETED', 'result': 'PASSED'}}
        self.put = mock.Mock(return_value=SimpleNamespace(ok=True))
        self.make_client = mock.Mock(side_effect=AssertionError('Device Farm call during import'))
        boto3 = ModuleType('boto3')
        boto3.client = self.make_client
        botocore = ModuleType('botocore')
        botocore.exceptions = ModuleType('botocore.exceptions')
        botocore.exceptions.ClientError = FakeClientError
        requests = ModuleType('requests')
        requests.put = self.put
        arnparse = ModuleType('arnparse')
        arnparse.arnparse = lambda arn: SimpleNamespace(resource=arn.split(':', 5)[-1])
        stack.enter_context(mock.patch.dict(sys.modules, {
            'boto3': boto3, 'botocore': botocore, 'botocore.exceptions': botocore.exceptions,
            'requests': requests, 'arnparse': arnparse,
        }))
        # Import the real configuration reader afresh with each test's environment.
        for name in ('cdk', 'cdk.util', 'cdk.util.devicefarm_util', 'util', 'util.env_util'):
            sys.modules.pop(name, None)
        spec = importlib.util.spec_from_file_location('devicefarm_job', CI_DIR / 'devicefarm_job.py')
        self.job = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.job)
        self.make_client.side_effect = None
        self.make_client.return_value = self.client
        self.job.time = self.clock
        self.job.datetime = SimpleNamespace(datetime=SimpleNamespace(now=self.clock.now),
                                            timedelta=datetime.timedelta)

    @staticmethod
    def new_upload(projectArn, name, type, contentType):
        arn = {'ANDROID_APP': APP_UPLOAD, 'INSTRUMENTATION_TEST_PACKAGE': TEST_UPLOAD}[type]
        return {'upload': {'arn': arn, 'url': f'https://example.invalid/{name}',
                           'name': name, 'status': 'INITIALIZED'}}

    def cli(self, *args):
        with mock.patch.object(sys, 'argv', ['devicefarm_job.py', *args]):
            return self.job.main()

    def start(self, *args):
        return self.cli('start', '--state-file', str(self.state), *args)

    def existing_run(self):
        self.state.write_text(json.dumps({'arn': RUN, 'region': REGION, 'name': 'Offline run',
                                          'url': 'https://example.invalid/run',
                                          'scheduled_at': self.clock.time()}))

    def assert_scheduled_run(self):
        self.client.schedule_run.assert_called_once_with(
            projectArn=PROJECT, devicePoolArn=POOL, name='Offline run', appArn=APP_UPLOAD,
            test={'type': 'INSTRUMENTATION', 'testPackageArn': TEST_UPLOAD},
        )

    def test_arns_bypass_lookup_even_with_names_set(self):
        os.environ.update(ARN_SETTINGS)
        self.assertEqual(self.start(), 0)
        self.make_client.assert_called_once_with('devicefarm', region_name=REGION)
        self.client.get_paginator.assert_not_called()
        self.assert_scheduled_run()
        self.assertEqual(self.client.get_upload.call_args_list,
                         [mock.call(arn=APP_UPLOAD), mock.call(arn=TEST_UPLOAD)])
        self.assertFalse(self.state.exists())

    def test_names_resolve_across_pages_in_selected_project(self):
        # Existing callers can construct args without the new legacy_timeouts option.
        args = SimpleNamespace(state_file=self.state, max_wait_minutes=60, resumable=False)
        self.assertEqual(self.job.start(args), 0)
        self.projects.paginate.assert_called_once_with()
        self.pools.paginate.assert_called_once_with(arn=PROJECT)
        self.assert_scheduled_run()
        self.assertFalse(self.state.exists())

    def test_project_arn_with_named_pool_only_looks_up_pool(self):
        os.environ['DEVICEFARM_PROJECT'] = PROJECT
        del os.environ['DEVICEFARM_PROJECT_NAME']
        self.assertEqual(self.start(), 0)
        self.client.get_paginator.assert_called_once_with('list_device_pools')
        self.pools.paginate.assert_called_once_with(arn=PROJECT)
        self.assert_scheduled_run()

    def test_unknown_project_does_not_upload_or_schedule(self):
        self.projects.paginate.return_value = [{'projects': []}]
        with self.assertRaises(ValueError):
            self.start()
        self.client.create_upload.assert_not_called()
        self.client.schedule_run.assert_not_called()
        self.assertFalse(self.state.exists())

    def test_unsuccessful_terminal_results_fail_and_clear_state(self):
        for status, result in [('COMPLETED', 'FAILED'), ('ERRORED', 'ERRORED')]:
            with self.subTest(status=status, result=result):
                self.client.get_run.return_value = {'run': {'status': status, 'result': result}}
                self.assertEqual(self.start(), 1)
                self.assertFalse(self.state.exists())
        self.client.stop_run.assert_not_called()

    def test_resumable_timeout_then_wait_with_fresh_client(self):
        self.client.get_run.return_value = {'run': {'status': 'RUNNING', 'result': 'PENDING'}}
        self.assertEqual(self.start('--max-wait-minutes', '1', '--resumable'), 0)
        self.assertEqual(self.clock.elapsed, 60)
        self.client.stop_run.assert_not_called()
        self.assertEqual(json.loads(self.state.read_text())['arn'], RUN)

        fresh_client = mock.Mock(spec=['get_run'])
        fresh_client.get_run.return_value = {'run': {'status': 'COMPLETED', 'result': 'PASSED'}}
        self.make_client.reset_mock(return_value=True)
        self.make_client.return_value = fresh_client
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(self.cli('wait', '--state-file', str(self.state)), 0)
        self.make_client.assert_called_once_with('devicefarm', region_name=REGION)
        fresh_client.get_run.assert_called_once_with(arn=RUN)
        self.client.schedule_run.assert_called_once()
        self.assertFalse(self.state.exists())

    def test_nonresumable_timeout_includes_uploads_and_stops_run(self):
        def slow_put(*args, **kwargs):
            self.clock.sleep(20)
            return SimpleNamespace(ok=True)

        self.put.side_effect = slow_put
        self.client.get_run.return_value = {'run': {'status': 'RUNNING', 'result': 'PENDING'}}
        self.assertEqual(self.start('--max-wait-minutes', '1'), 1)
        self.assertEqual(self.clock.elapsed, 60)
        self.client.stop_run.assert_called_once_with(arn=RUN)
        self.assertFalse(self.state.exists())

    def assert_legacy_timeout(self, *argv):
        os.environ.update(ARN_SETTINGS)
        del os.environ['DEVICEFARM_PROJECT_NAME'], os.environ['DEVICEFARM_DEVICE_POOL_NAME']
        # Processing, not the HTTP PUT, takes longer than the modern limit.
        processing_started = {}

        def slow_processing(arn):
            started = processing_started.setdefault(arn, self.clock.elapsed)
            status = 'SUCCEEDED' if self.clock.elapsed - started >= 6 * 60 else 'PROCESSING'
            return {'upload': {'status': status}}

        self.client.get_upload.side_effect = slow_processing
        self.client.get_run.return_value = {'run': {'status': 'RUNNING', 'result': 'PENDING'}}
        scheduled_at = []
        scheduled_run = self.client.schedule_run.return_value

        def schedule(**kwargs):
            scheduled_at.append(self.clock.elapsed)
            return scheduled_run

        self.client.schedule_run.side_effect = schedule
        with mock.patch.object(self.job, 'DEFAULT_STATE_FILE', str(self.state)):
            self.assertEqual(self.cli(*argv), 1)
        self.assert_scheduled_run()
        self.assertEqual([call.kwargs['timeout'] for call in self.put.call_args_list], [300, 300])
        self.assertGreaterEqual(scheduled_at[0], 12 * 60)
        self.assertEqual(self.clock.elapsed - scheduled_at[0], 60 * 60)
        self.client.stop_run.assert_called_once_with(arn=RUN)
        self.assertFalse(self.state.exists())

    def test_invalid_command_does_not_fall_back_to_start(self):
        with self.assertRaises(SystemExit) as failure:
            self.cli('unknown-command')
        self.assertEqual(failure.exception.code, 2)
        self.make_client.assert_not_called()

    def test_no_arguments_use_legacy_timeouts(self):
        self.assert_legacy_timeout()

    def test_explicit_legacy_timeouts(self):
        self.assert_legacy_timeout('start', '--legacy-timeouts')

    def test_modern_upload_timeout_does_not_schedule(self):
        self.client.get_upload.return_value = {'upload': {'status': 'PROCESSING'}}
        with self.assertRaisesRegex(Exception, 'did not finish processing'):
            self.start()
        self.assertEqual(self.clock.elapsed, 5 * 60)
        self.client.schedule_run.assert_not_called()
        self.assertFalse(self.state.exists())

    def test_legacy_upload_timeout_does_not_schedule(self):
        self.client.get_upload.return_value = {'upload': {'status': 'PROCESSING'}}
        with self.assertRaisesRegex(Exception, 'did not finish processing'):
            self.start('--legacy-timeouts')
        self.assertEqual(self.clock.elapsed, 30 * 60)
        self.client.schedule_run.assert_not_called()
        self.assertFalse(self.state.exists())

    def test_rejected_upload_does_not_schedule(self):
        self.client.get_upload.return_value = {'upload': {'status': 'FAILED', 'message': 'bad APK'}}
        with self.assertRaisesRegex(Exception, 'bad APK'):
            self.start()
        self.client.schedule_run.assert_not_called()
        self.assertFalse(self.state.exists())

    def test_expired_credentials_fail_without_attempting_stop(self):
        for code in ('ExpiredToken', 'ExpiredTokenException'):
            with self.subTest(code=code):
                self.client.get_run.side_effect = FakeClientError(code)
                self.assertEqual(self.start('--resumable'), 1)
                self.assertTrue(self.state.exists())
        self.client.stop_run.assert_not_called()

    def test_unexpected_poll_error_attempts_stop_and_keeps_state_on_stop_error(self):
        self.client.get_run.side_effect = RuntimeError('poll failed')
        self.client.stop_run.side_effect = FakeClientError('AccessDeniedException')
        with self.assertRaisesRegex(RuntimeError, 'poll failed'):
            self.start()
        self.client.stop_run.assert_called_once_with(arn=RUN)
        self.assertTrue(self.state.exists())

    def test_stop_cancels_active_run_without_start_environment(self):
        self.existing_run()
        self.client.get_run.return_value = {'run': {'status': 'RUNNING'}}
        with mock.patch.dict(os.environ, {}, clear=True):
            self.assertEqual(self.cli('stop', '--state-file', str(self.state)), 0)
        self.make_client.assert_called_once_with('devicefarm', region_name=REGION)
        self.client.stop_run.assert_called_once_with(arn=RUN)
        self.assertFalse(self.state.exists())

    def test_stop_failure_does_not_discard_state(self):
        self.existing_run()
        self.client.get_run.return_value = {'run': {'status': 'RUNNING'}}
        self.client.stop_run.side_effect = FakeClientError('AccessDeniedException')
        with self.assertRaises(FakeClientError):
            self.cli('stop', '--state-file', str(self.state))
        self.client.stop_run.assert_called_once_with(arn=RUN)
        self.assertTrue(self.state.exists())

    def test_stop_is_idempotent_for_missing_or_finished_runs(self):
        self.assertEqual(self.cli('stop', '--state-file', str(self.state)), 0)
        self.assertEqual(self.cli('wait', '--state-file', str(self.state)), 1)
        self.make_client.assert_not_called()
        for status in ('COMPLETED', 'ERRORED', 'STOPPING'):
            with self.subTest(status=status):
                self.existing_run()
                self.client.get_run.return_value = {'run': {'status': status}}
                self.assertEqual(self.cli('stop', '--state-file', str(self.state)), 0)
                self.assertFalse(self.state.exists())
        self.client.stop_run.assert_not_called()


if __name__ == '__main__':
    unittest.main()
