"""Build the independent verifiers and replay a finite case or check Yanitski v1."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
REF = json.loads((HERE / 'reference.json').read_text())
LEVELS = {'small/ring10.txt': 0, 'small/P1-8373.txt': 1, 'P2-51173.txt': 2, 'P3-300663.txt': 3}


def digest(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(2**20), b''):
            h.update(block)
    return h.hexdigest()


def check(path, wanted):
    if digest(path) != wanted:
        raise RuntimeError(f'SHA-256 mismatch for {path}')


def command(*cmd):
    print('>', *cmd, flush=True)
    subprocess.run(cmd, check=True)


def compile_one(stem):
    command(os.environ.get('CXX', 'g++'), '-std=c++17', '-O3', '-Wall', '-Wextra',
            '-fopenmp', '-fsanitize=undefined', '-fno-sanitize-recover=all',
            HERE / (stem + '.cpp'), '-o', stem)


def edge_check(path, entry):
    check(path, entry['edges'])
    with open(path, 'rb') as f:
        count = sum(b.count(b'\n') for b in iter(lambda: f.read(2**20), b''))
    if count != entry['contacts']:
        raise RuntimeError(f'Unexpected edge count {count}')
    print('Matched', count, 'edges with SHA-256', entry['edges'], flush=True)


def certify(path, entry, dual):
    check(path, entry['coordinates'])
    for program in ('boxes', 'rotated') if dual else ('boxes',):
        out = Path(program + '.edges')
        command('./' + program, path, str(entry['n']), out)
        edge_check(out, entry)
        out.unlink()


def archive(zpath):
    check(zpath, REF['archive'])
    compile_one('all')
    with ZipFile(zpath) as z:
        for name, entry in REF['data'].items():
            print('Checking', name, flush=True)
            # Only read the ten fixed coordinate data members. Never execute archive code.
            data = z.read('average-kissing-code/packings/' + name)
            Path('input.txt').write_bytes(data)
            command('./all', 'input.txt', 'original')
            check('original.phi', entry['coordinates'])
            edge_check('original.edges', entry)
            if name in LEVELS:
                k = LEVELS[name]
                # Sort by the signed integer coefficient tuple rather than by text.
                rows = Path('original.phi').read_bytes().splitlines(keepends=True)
                rows.sort(key=lambda row: tuple(map(int, row.split())))
                h = hashlib.sha256()
                for row in rows:
                    h.update(row)
                if h.hexdigest() != REF['levels'][k]['coordinates']:
                    raise RuntimeError('The original set differs from the regenerated set')
                print('Matched P' + str(k), 'as an unordered set')
            if name == 'P3-300663.txt':
                certify('original.phi', entry, True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level', type=int, choices=range(6), default=3)
    parser.add_argument('--archive', type=Path, help='also check all ten v1 data files by exhaustive comparison')
    parser.add_argument('--dual', action='store_true', help='add the rotated verification on the requested level')
    parser.add_argument('--save', type=Path, help='save the regenerated phi file at a new path')
    args = parser.parse_args()
    zpath = args.archive.resolve() if args.archive else None
    save = args.save.resolve() if args.save else None
    os.environ.setdefault('OMP_NUM_THREADS', '4')
    original = Path.cwd()
    with tempfile.TemporaryDirectory(prefix='cassini-packing-') as tmp:
        try:
            os.chdir(tmp)
            for name in ('build', 'boxes', 'rotated'):
                compile_one(name)
            last = max(args.level, 3 if zpath else 0)
            command(sys.executable, '-I', HERE / 'rings.py', str(last))
            for k in range(last + 1):
                phi = Path(f'gen{k}.phi')
                entry = REF['levels'][k]
                command('./build', f'level{k}.txt', phi)
                check(phi, entry['coordinates'])
                if k == args.level:
                    certify(phi, entry, args.dual)
                    if save:
                        with phi.open('rb') as src, save.open('xb') as dst:
                            shutil.copyfileobj(src, dst)
                        check(save, entry['coordinates'])
                phi.unlink()
            if zpath:
                archive(zpath)
        finally:
            os.chdir(original)
    print('PASS', flush=True)


if __name__ == '__main__':
    main()
