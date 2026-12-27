"""Regenerate the scalar interface comparison with exact rational arithmetic."""
import argparse
from fractions import Fraction as Q
from pathlib import Path

TABLE = Path(__file__).resolve().parent / "data" / "comparison.csv"


def rows():
    a, b, p = Q(3, 100), Q(3, 200), Q(1, 2)
    left, right = a / (1 + p), b / (1 - p)
    assert (left, right) == (Q(1, 50), Q(3, 100))
    assert b == a / 2 and b / (1 - p) < a / (1 - p) and left < right
    assert (1 + p) * Q(1, 100) == (1 - p) * a
    assert b + Q(1, 200) == (1 - p) * Q(1, 25)
    yield "update,trial,response_a,response_b,iterate_a,iterate_b"
    x = y = Q(0)
    for k in range(11):
        s = Q(k, 250)
        assert x - left == (-p) ** k * (-left)
        assert y - right == p ** k * (-right)
        values = [s, a - p*s, b + p*s, x, y]
        strings = [format(float(t), ".15f").rstrip("0").rstrip(".") for t in values]
        assert list(map(Q, strings)) == values
        yield ",".join([str(k), *strings])
        x, y = a - p*x, b + p*y


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    args = cli.parse_args()
    text = "\n".join(rows()) + "\n"
    if args.write:
        TABLE.write_bytes(text.encode("ascii"))
    assert TABLE.read_text(encoding="ascii") == text
    print("Two affine responses and eleven states checked as rational numbers.")
