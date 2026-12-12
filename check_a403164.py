"""Independent finite checks of Ayman Sulaiman Al Adawi's OEIS A403164.

Source: https://oeis.org/A403164, revision 23, 2026-12-11.
Prepared with AI assistance (OpenAI Codex). Python 3.9+, standard library only.

    python check_a403164.py
    python check_a403164.py --through 12 --b-file b403164.txt

The optional local table is available at https://oeis.org/A403164/b403164.txt.
No network access is needed. These checks are numerical evidence only.
"""

import argparse
from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path


def increasing_cycles(p):
    """Return the number of 3-cycles, or None for a nonincreasing cycle.

    Labels are 0,...,n-1. Each first unvisited label is its cycle minimum.
    Follow the actual arrows. Only the closing edge may go down.
    """
    seen = [False] * len(p)
    triples = 0
    for start in range(len(p)):
        if seen[start]:
            continue
        current = start
        length = 1
        seen[start] = True
        while p[current] != start:
            if p[current] < current:
                return None
            current = p[current]
            seen[current] = True
            length += 1
        if length == 3:
            triples += 1
    return triples


def count_by_cycles(words):
    counts = Counter()
    for p in words:
        k = increasing_cycles(p)
        if k is not None:
            counts[k] += 1
    return counts


def all_avoiders(n):
    """Literal test of every increasing triple of positions in every word."""
    for p in permutations(range(n)):
        if not any(a < b < c for a, b, c in combinations(p, 3)):
            yield p


def insert_maximum(n):
    """Generate all 123-avoiders, independently of cycle structure.

    Removing the maximum preserves avoidance. Inserting it creates a 123
    exactly when the part to its left contains an increasing pair. Thus the
    allowed left parts are the decreasing prefixes, including the empty one.
    """
    if n == 0:
        yield ()
        return
    for p in insert_maximum(n - 1):
        for i in range(n):
            if i >= 2 and p[i - 2] < p[i - 1]:
                break
            yield p[:i] + (n - 1,) + p[i:]


def coefficient(n, poly, correction):
    """Extract [x^n] (P/sqrt(1-4*x*x) - Q)/(2*x*(1-x)^2) exactly."""
    def inverse_root(k):
        return comb(k, k // 2) if k >= 0 and k % 2 == 0 else 0

    twice = 0
    for degree in range(n + 2):
        value = sum(c * inverse_root(degree - i) for i, c in enumerate(poly))
        if degree < len(correction):
            value -= correction[degree]
        if degree == 0 and value != 0:
            raise ArithmeticError("The pole at zero did not cancel")
        twice += (n + 2 - degree) * value
    if twice % 2:
        raise ArithmeticError("Nonintegral coefficient")
    return twice // 2


def formula(n):
    return coefficient(n, (1, 3, -2, -7), (1, 1, 2, -3))


def verify_table(path):
    rows = 0
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        data = line.partition("#")[0].strip()
        if data:
            n, value = map(int, data.split())
            if n != rows or formula(n) != value:
                raise ValueError(f"Unexpected table row: {data}")
            rows += 1
    if not rows:
        raise ValueError("Empty table")
    print(f"Formula agrees with the supplied table for n = 0..{rows - 1}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=14, help="largest n (default 14)")
    parser.add_argument("--b-file", type=Path, help="optional local OEIS table")
    args = parser.parse_args()
    if args.through < 0:
        parser.error("--through must be nonnegative")

    # The enumerators above use none of the following formulas or cycle bounds.
    parts = [
        ((1, 0, -3, 2), (1, -2, 1)),
        ((0, 2, 1, -6), (0, 2, 1, -2)),
        ((0, 1, 0, -3), (0, 1, 0, -1)),
    ]
    print(" n       k=0       k=1       k=2     total   formula   all n!")
    for n in range(args.through + 1):
        observed = count_by_cycles(insert_maximum(n))
        if n <= 9 and count_by_cycles(all_avoiders(n)) != observed:
            raise ValueError(f"Enumerators disagree at n={n}")
        expected = [coefficient(n, p, q) for p, q in parts]
        total = sum(observed.values())
        if total != formula(n) or any(k > 2 for k in observed):
            raise ValueError(f"Unexpected cycle counts at n={n}: {observed}")
        if [observed[k] for k in range(3)] != expected:
            raise ValueError(f"Refinement mismatch at n={n}: {observed} vs {expected}")
        direct = "OK" if n <= 9 else "-"
        print(f"{n:2d}{observed[0]:10d}{observed[1]:10d}{observed[2]:10d}"
              f"{total:10d}{formula(n):10d}{direct:>9s}")
    if args.b_file:
        verify_table(args.b_file)


if __name__ == "__main__":
    main()
