"""Small end-to-end positive and negative controls for the two accelerated scans."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import resource
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    if not __debug__:
        sys.exit('Run with assertions enabled')
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.environ['OMP_NUM_THREADS'] = '2'
    with TemporaryDirectory() as tmp:
        def run(*args, expected=0):
            result = subprocess.run(args, cwd=tmp, capture_output=True, text=True)
            if expected == 'reject':
                assert result.returncode != 0
            else:
                assert result.returncode == expected, (args, result.stdout, result.stderr)
            return result

        for name in ('build', 'boxes', 'rotated'):
            run(os.environ.get('CXX', 'g++'), '-std=c++17', '-O2', '-fopenmp',
                '-fsanitize=undefined', '-fno-sanitize-recover=all',
                str(HERE / (name + '.cpp')), '-o', name)
        path = Path(tmp)
        (path / 'one').write_text('- 0\n')
        run('./build', 'one', 'cell')
        cell = (path / 'cell').read_text().splitlines()
        assert len(cell) == 120
        # Two nested caps about the same axis. The second comes from
        # reflecting the antipodal cap in the first mirror.
        outer = '0 2 0 0 0 0 0 0 1 0'
        inner = '10 18 0 0 0 0 0 0 3 6'
        far = '0 -2 0 0 0 0 0 0 1 0'
        cases = {
            'full cell': (cell, 720),
            'reversed cell': (cell[::-1], 720),
            'one removed': (cell[:-1], 708),
            'duplicate': (cell + [cell[0]], 'overlap'),
            'nested': ([outer, inner, far], 'overlap'),
            'bad norm': (cell[:-1] + ['0 0 0 0 0 0 0 0 1 0'], 'reject'),
            'negative fifth': ([outer, far, '0 0 0 2 0 0 0 0 -1 0'], 'reject')
        }
        for label, (rows, target) in cases.items():
            (path / 'in').write_text('\n'.join(rows) + '\n')
            for program in ('boxes', 'rotated'):
                expectation = 0 if isinstance(target, int) else 1 if target == 'overlap' else 'reject'
                r = run('./' + program, 'in', str(len(rows)), program + '.edges', expected=expectation)
                if target == 'overlap':
                    assert 'overlap' in r.stdout + r.stderr
            if isinstance(target, int):
                data = (path / 'boxes.edges').read_bytes()
                assert data == (path / 'rotated.edges').read_bytes() and data.count(b'\n') == target
            print('PASS', label)


if __name__ == '__main__':
    main()
