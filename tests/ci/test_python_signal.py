# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0 OR ISC

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SIGNAL_HELPER = Path(__file__).resolve().parent / 'integration' / 'python_signals.sh'
TEST_OPTS = 'test_asyncio test_ssl; literal'

PROBE = '''
import os
import signal
import subprocess
import sys

handler = signal.getsignal(signal.SIGINT)
assert handler in (signal.SIG_IGN, signal.default_int_handler)
if sys.argv[1:] == ['--worker']:
    try:
        os.kill(os.getpid(), signal.SIGINT)
    except KeyboardInterrupt:
        print('worker: KeyboardInterrupt')
    else:
        print('worker: SIGINT ignored')
else:
    print('parent: ' + ('ignored' if handler == signal.SIG_IGN else 'default'), flush=True)
    print(repr(sys.argv[1:]), flush=True)
    subprocess.run([sys.executable, '-I', __file__, '--worker'], check=True,
                   start_new_session=True, timeout=5)
'''


class PythonSignalTest(unittest.TestCase):
    def run_from_shell(self, mode, *command, cwd=None):
        # Start Bash with a known disposition even if this test itself ran in
        # the background. In background mode Bash itself sets SIGINT to SIG_IGN.
        sigint = '--ignore-signal=INT' if mode == 'ignored' else '--default-signal=INT'
        script = '''
            set -eu
            source "$1"
            mode=$2
            shift 2
            trap '' USR1
            if [[ "$mode" == background ]]; then
                set +m
                "$@" &
                wait "$!"
            else
                "$@"
            fi
        '''
        return subprocess.run(
            ['env', sigint, 'bash', '-c', script, 'bash', str(SIGNAL_HELPER), mode, *command],
            cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, timeout=10,
        )

    def test_make_and_worker_inherit_sigint(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'signal probe.py').write_text(PROBE)
            (root / 'Makefile').write_text(
                'test:\n\t@exec "$(PYTHON)" -I "signal probe.py" "$(TESTOPTS)"\n'
            )
            for mode in ('foreground', 'ignored', 'background'):
                with self.subTest(mode=mode):
                    result = self.run_from_shell(
                        mode, 'run_with_default_sigint', 'make', '-j2', '--no-print-directory',
                        'test', f'PYTHON={sys.executable}', f'TESTOPTS={TEST_OPTS}', cwd=root,
                    )
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertEqual(result.stdout.splitlines(),
                                     ['parent: default', repr([TEST_OPTS]), 'worker: KeyboardInterrupt'])

    def test_direct_command_preserves_arguments_and_exit_status(self):
        code = '''
import signal
import sys

assert signal.getsignal(signal.SIGUSR1) == signal.SIG_IGN
print(signal.getsignal(signal.SIGINT) is signal.default_int_handler)
print(repr(sys.argv[1:]))
sys.exit(47)
'''
        args = ['', 'path with spaces', '$(literal); *']
        for mode in ('foreground', 'ignored', 'background'):
            for wrapped in (False, True):
                with self.subTest(mode=mode, wrapped=wrapped):
                    command = [sys.executable, '-I', '-c', code, *args]
                    if wrapped:
                        command.insert(0, 'run_with_default_sigint')
                    result = self.run_from_shell(mode, *command)
                    self.assertEqual(result.returncode, 47, result.stdout)
                    self.assertEqual(result.stdout.splitlines(),
                                     [str(wrapped or mode == 'foreground'), repr(args)])


if __name__ == '__main__':
    unittest.main()
