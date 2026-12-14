#!/usr/bin/env python3
"""Exact numerical checks for OEIS A402918, revision 11 (Python 3.9+).

    python check_a402918.py
    python check_a402918.py --terms 100 --pointwise 12

The geometric computations use only the original walk. The first method
sweeps horizontal edges. The second follows the quadrant of every vertex
relative to each cell center. Neither uses the rectangle decomposition.
Source: https://oeis.org/A402918
Data: https://github.com/oeis/oeisdata/blob/main/seq/A402/A402918.seq
"""

import argparse
from collections import Counter, defaultdict
from itertools import accumulate, count
from math import lcm


# The three data lines of revision 11, followed separately by the proposed
# numerator in ascending powers, including the constant coefficient.
LISTED = (
    1, 2, 8, 57, 40, 96, 209, 134, 280, 457, 284, 560, 801, 490, 936, 1241, 752, 1408,
    1777, 1070, 1976, 2409, 1444, 2640, 3137, 1874, 3400, 3961, 2360, 4256, 4881,
    2902, 5208, 5897, 3500, 6256, 7009, 4154, 7400, 8217, 4864, 8640, 9521, 5630, 9976, 10921,
)
NUMERATOR = (0, 1, 2, 8, 54, 34, 72, 41, 20, 16)


def walk(k):
    """List every vertex through the first joint reset of length and direction."""
    x = y = 0
    dx, dy = 1, 0
    vertices = [(x, y)]
    for j in range(lcm(k, 4)):
        length = 1 + j % k
        x += length * dx
        y += length * dy
        vertices.append((x, y))
        dx, dy = -dy, dx
    if (x, y, dx, dy) != (0, 0, 1, 0):
        raise AssertionError(f"Failed to close at k={k}")
    return vertices


def quadrant_winding(vertices, i, j):
    """Winding around (i+1/2, j+1/2) from signed quadrant transitions."""
    # The indices of NE, NW, SW, SE are 0, 1, 2, 3 in positive order.
    # Integer x > i is equivalent to x > i+1/2, and likewise for y.
    def quadrant(x, y):
        if y > j:
            return 0 if x > i else 1
        return 3 if x > i else 2

    previous = quadrant(*vertices[0])
    turns = 0
    for x, y in vertices[1:]:
        current = quadrant(x, y)
        change = (current - previous) % 4
        # An axis-parallel segment crosses at most one quadrant boundary.
        if change == 2:
            raise AssertionError("Opposite quadrants on one edge")
        turns += -1 if change == 3 else change
        previous = current
    winding, remainder = divmod(turns, 4)
    if remainder:
        raise AssertionError("Incomplete turn on a closed walk")
    return winding


def winding_histogram(vertices, pointwise):
    """Count cells by signed winding inside the vertex bounding box."""
    xs, ys = zip(*vertices)
    left, right = min(xs), max(xs)
    bottom, top = min(ys), max(ys)
    events = defaultdict(list)
    for (x, y), (u, v) in zip(vertices, vertices[1:]):
        if y == v:
            events[y].append((x - left, u - left))

    # Below the walk every winding is zero. On moving up across an
    # eastward edge add 1 to all columns it spans, and subtract 1 for
    # a westward edge. A difference array performs either update.
    diff = [0] * (right - left + 1)
    hist = Counter()
    for j in range(bottom, top + 1):
        for start, end in events[j]:
            diff[start] += 1
            diff[end] -= 1
        if j == top:
            break
        row = list(accumulate(diff))
        if row.pop() != 0:
            raise AssertionError("Nonzero winding to the right of the box")
        if pointwise:
            for i, w in enumerate(row, left):
                expected = quadrant_winding(vertices, i, j)
                if w != expected:
                    raise AssertionError(f"Cell ({i},{j}): sweep {w}, quadrants {expected}")
        hist.update(row)
    if any(diff) or sum(hist.values()) != (right - left) * (top - bottom):
        raise AssertionError("Inconsistent bounding box or exterior winding")
    return hist


def proposed_term(n):
    if n % 3 == 1:
        num, den = 16*n*n - 24*n + 11, 3
    elif n % 3 == 2:
        num, den = 28*n*n - 82*n + 70, 9
    else:
        num, den = 16*n*n - 56*n + 48, 3
    value, remainder = divmod(num, den)
    if remainder:
        raise AssertionError(f"Nonintegral formula at n={n}")
    return value


def check(terms, pointwise):
    measured = [0]
    total_cells = cross_checked = 0
    print("     n      k    nonzero   max w   counts for positive w (first nine terms)")
    for k in count(1):
        if k % 4 == 0:
            continue
        n = len(measured)
        hist = winding_histogram(walk(k), n <= pointwise)
        cells = sum(hist.values())
        total_cells += cells
        if n <= pointwise:
            cross_checked += cells
        area = cells - hist[0]  # All nonzero values count once, regardless of sign.
        measured.append(area)
        if min(hist) < 0:
            raise AssertionError(f"Negative winding at n={n}, k={k}")
        if area != proposed_term(n):
            raise AssertionError(f"Formula mismatch at n={n}, k={k}: measured {area}")
        if n <= len(LISTED) and area != LISTED[n - 1]:
            raise AssertionError(f"OEIS mismatch at n={n}, k={k}: measured {area}")

        # Multiply the *measured* series by 1 - 3x^3 + 3x^6 - x^9.
        coefficient = sum(c * measured[n - lag] for lag, c in
                          ((0, 1), (3, -3), (6, 3), (9, -1)) if lag <= n)
        target = NUMERATOR[n] if n < len(NUMERATOR) else 0
        if coefficient != target:
            raise AssertionError(f"Numerator mismatch at degree {n}: {coefficient}")
        if n <= 9 or n == len(LISTED) or n > terms - 3:
            detail = {w: hist[w] for w in sorted(hist) if w} if n <= 9 else ""
            print(f"{n:6d} {k:6d} {area:10d} {max(hist):7d}   {detail}")
        if n == terms:
            break
    print(f"PASS  piecewise formula and generating function through n={terms}")
    print(f"PASS  first {min(terms, len(LISTED))} OEIS terms; no negative windings")
    print(f"Swept {total_cells:,} cells; quadrant check on {cross_checked:,} "
          f"cells through n={min(pointwise, terms)}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--terms", type=int, default=600, help="number of terms (default 600)")
    parser.add_argument("--pointwise", type=int, default=len(LISTED),
                        help="also use quadrants on this many initial terms (default 46)")
    args = parser.parse_args()
    if args.terms < 1 or args.pointwise < 0:
        parser.error("require --terms >= 1 and --pointwise >= 0")
    check(args.terms, args.pointwise)
