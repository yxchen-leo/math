"""Run every finite inequality check in this proof, including the C recurrences."""
from pathlib import Path
import argparse
import os
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
GROUPS = ('line_bounds', 'verify_two', 'verify_three', 'verify_four',
          'cross_edges', 'refined_layers', 'three_layers', 'two_layers', 'high_bounds')


def run(group, compiler, bundled):
    print("Checking", group, flush=True)
    command = [sys.executable, '-B', str(BASE / (group + '.py'))]
    if group.startswith('verify_'):
        command += ['--cc', compiler]
        if bundled:
            command += ['--lean-bundled']
    with tempfile.TemporaryDirectory() as tmp:
        if (BASE / (group + '.c')).is_file():
            binary = Path(tmp) / (group + ('.exe' if os.name == 'nt' else ''))
            flags = ['-std=c99', '-Wall', '-Wextra', '-O2', '-ftrapv']
            if bundled:
                flags += ['-DLEAN_BUNDLED', '-fuse-ld=lld']
            subprocess.run([compiler, *flags, str(BASE / (group + '.c')), '-o',
                            str(binary)], cwd=tmp, check=True)
            command += [str(binary)]
            if group == 'two_layers':
                command += ['--independent']
        subprocess.run(command, cwd=tmp, check=True)
    print("Passed", group, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--lean-bundled', action='store_true')
    parser.add_argument('--only', choices=GROUPS)
    options = parser.parse_args()
    cc = shutil.which(options.cc)
    if not cc:
        raise RuntimeError('A C99 compiler with 128-bit integers is required.')
    cc = str(Path(cc).resolve())
    for name in ([options.only] if options.only else GROUPS):
        run(name, cc, options.lean_bundled)
    if not options.only:
        print('All finite checks passed. For d >= 1024 see the analytic argument in the text.')
