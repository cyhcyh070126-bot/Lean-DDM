"""Archive the bar and local observation tables with portable accuracy tests."""
import argparse
import csv
from io import StringIO
from math import isclose, isfinite

from fitted_bar import tables
from read_cost import section_table, block_table
from study import as_csv, DATA


def check(name, head, rows, write):
    path = DATA/(name+'.csv')
    if write:
        raw = as_csv([dict(zip(head, row, strict=True)) for row in rows])
        path.write_bytes(raw.encode('ascii'))
    saved = list(csv.reader(StringIO(path.read_text('ascii'))))
    assert saved[0] == head
    for row, reference in zip(rows, saved[1:], strict=True):
        for key, x, target in zip(head, row, reference, strict=True):
            if isinstance(x, str):
                assert x == target
            elif isinstance(x, int):
                assert x == int(target)
            else:
                assert isfinite(x)
                assert isclose(x, float(target), abs_tol=1.e-11, rel_tol=1.e-9), (
                    name, key, x, target)
    print(name, len(rows))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    studies = tables()
    studies.update(observations=section_table(), blocks=block_table())
    for name, (head, rows) in studies.items():
        check(name, head, rows, args.write)
