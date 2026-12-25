"""Identify the exact isometry between the PR witness and the v1 Q data.

Inputs are the PR's answer.txt, the edge file written by verify.cpp and code.zip.
The target digests come from the exhaustive archive replay. No download required.
"""
from hashlib import sha256
from zipfile import ZipFile
from fractions import Fraction
from pathlib import Path
import json
import sys

DATA = json.loads((Path(__file__).resolve().parents[1] / 'reference.json').read_text())
TARGET = DATA['data']['Q-25599.txt']
ANSWER = '205e033f3aa1cf790cc7c98aa095994fdc282ecc938c2a83baec34fbd9f4342b'
EDGES = 'b7e9d52275bac4075ccb69f8a047525bf3a4d78c49f2899919a592a3f1941088'


def convert(row):
    # theta^2 = 2 + phi, alpha = theta*phi. Divide the last pair by phi.
    values = []
    for i, token in enumerate(row.split()):
        c = list(map(int, token.split(',')))
        c += [0] * (4 - len(c))
        h = int(i == 4)
        assert len(c) == 4 and c[1-h] == c[3-h] == 0
        a, b = c[h] + 2*c[h+2], c[h+2]
        values.extend((b-a, a) if h else (a, b))
    assert len(values) == 10
    return tuple(values)


def mirror(v, p):
    # Half of p.x - 2 phi^2 s, in the (1,phi) basis
    u = sum(t*z for t, z in zip(p, v[::2]))
    w = sum(t*z for t, z in zip(p, v[1::2]))
    assert u % 2 == w % 2 == 0
    a, b = u//2 - v[8] - v[9], w//2 - v[8] - 2*v[9]
    result = []
    for t, c, d in zip(p, v[::2], v[1::2]):
        result.extend((c-t*(2*a+b), d-t*(a+3*b)))
    return tuple(result) + (v[8]-2*a, v[9]-2*b)


def archive_point(row):
    # alpha^2 = 3 + 4 phi. Decode without using the C++ parser.
    values = []
    for i, token in enumerate(row.split()):
        c = list(map(Fraction, token.split(',')))
        c += [0] * (4 - len(c))
        h = int(i == 4)
        assert len(c) == 4 and c[1-h] == c[3-h] == 0
        for value in (c[h] + 3*c[h+2], 4*c[h+2]):
            assert value == int(value)
            values.append(int(value))
    assert len(values) == 10
    return tuple(values)


def main(answer, edges, archive):
    assert sha256(answer).hexdigest() == ANSWER
    assert sha256(edges).hexdigest() == EDGES
    rows = answer.decode('ascii').splitlines()[3:]
    # PR -> Zenodo Q, first s_{v2}, then s_{v1} in the paper's notation.
    moved = [mirror(mirror(convert(row), (1, 1, 1, 1)), (2, 0, 0, 0)) for row in rows]
    assert len(set(moved)) == len(moved) == TARGET['n']
    assert sha256(archive.read_bytes()).hexdigest() == DATA['archive']
    with ZipFile(archive) as z:
        q = z.read('average-kissing-code/packings/Q-25599.txt').decode('ascii')
    data = [line for line in q.splitlines() if not line.startswith('#')]
    assert data[:3] == ['poly 5 0 -10 0 1', 'interval 3 4', 'n 25599']
    ordered = [archive_point(line) for line in data[3:]]
    assert len(ordered) == len(moved) and set(ordered) == set(moved)
    coordinates = ''.join(' '.join(map(str, row)) + ' \n' for row in ordered)
    assert sha256(coordinates.encode('ascii')).hexdigest() == TARGET['coordinates']
    idx = {row: i for i, row in enumerate(ordered)}
    ids = [idx[v] for v in moved]
    mapped = sorted(tuple(sorted(ids[int(t)] for t in row.split())) for row in edges.splitlines())
    assert len(set(mapped)) == len(mapped) == TARGET['contacts']
    graph = ''.join(f'{i} {j}\n' for i, j in mapped)
    assert sha256(graph.encode('ascii')).hexdigest() == TARGET['edges']
    print('Matched Q in archive order,', len(ordered), 'balls and', len(mapped), 'contacts')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        sys.exit('Usage: python3 match_q.py answer.txt pr.edges code.zip (assertions required)')
    main(Path(sys.argv[1]).read_bytes(), Path(sys.argv[2]).read_bytes(), Path(sys.argv[3]))
