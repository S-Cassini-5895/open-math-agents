"""Recount the positive control in the infinite grid, without modular arithmetic."""
from pathlib import Path
import sys

def count(rows):
    if [r[0] for r in rows] != list(range(1, 48)):
        raise ValueError('Expected exactly one square of each side 1 through 47')
    edges = set()
    for k, x, y in rows:
        if (x, y) != ({1: (0, 46), 2: (45, 0)}.get(k, (5 * ((47-k)//5),)*2)):
            raise ValueError('Control differs from the displayed witness')
        for i in range(k):
            for d in (0,k):
                edges.add(frozenset(((x+d, y+i), (x+d, y+i+1))))
                edges.add(frozenset(((x+i, y+d), (x+i+1, y+d))))
    vertical = sum(len({x for x, y in edge}) == 1 for edge in edges)
    horizontal = len(edges) - vertical
    if (vertical, horizontal) != (469, 470):
        raise ValueError('Edge count disagrees')
    print(f'Plane count: {vertical} vertical + {horizontal} horizontal = {len(edges)}')

if __name__ == '__main__':
    log = Path(sys.argv[1] if len(sys.argv) > 1 else 'control.log').read_text()
    rows = log.split('Torus solution: 939\n', 1)[1].splitlines()
    count([tuple(map(int, r.split())) for r in rows])
