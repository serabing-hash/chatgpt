"""Rational prefix checks for Section 4. Requires Python 3.9+."""
from fractions import Fraction as F
from itertools import product


def verify(B, depth):
    if B < 16 or B % 8:
        raise ValueError("B must be a multiple of eight, at least 16")
    d = B // 8
    top = F(d - 1, B - 1)
    count = 0
    for digits in product(range(d), repeat=depth):
        # X = 1/4 + U/B. All completions lie between lo and hi.
        lo = F(1, 4) + sum(F(a, B ** (i + 2)) for i, a in enumerate(digits))
        hi = lo + top / B ** (depth + 1)
        for r in range(1, depth + 2):
            j = B ** r
            left = j * lo
            right = j * hi
            base = left // 1
            if not 0 <= left - base <= right - base <= top < F(1, 8):
                raise ArithmeticError((digits, r, left, right))
            count += 1
    return count


if __name__ == "__main__":
    for base, depth in [(16, 7), (32, 5), (64, 4), (128, 3)]:
        print(f"B={base}, depth={depth}, intervals checked={verify(base, depth)}")
