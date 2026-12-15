# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Hudi He
"""A403329 stable ranks and exact multiplicities. Python 3.10+, standard library."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, permutations

FIRST = 14_265_645
GAPS = 460_276
M = [1, 2, 7]  # sorted leading permanents, including m_1 = 2
W = [1, 4, 18]


def extend(k):
    while len(W) <= k:
        j = len(W)
        M.append(4 * M[-1] - 2 * M[-2])
        W.append(4 * W[-1] - 2 * W[-2] + M[j] // 2)


def delta(k):
    extend(k)
    return W[k] - W[k-1]


def length_for(x):
    k = 3
    while delta(k) <= x:
        k += 1
    return k


def permanent(b, row):
    values = [1]
    weights = [a * b**i for i, a in enumerate(row)]
    for j in range(1, len(row)+1):
        values.append(sum(weights[i] * values[j-1-i] for i in range(j)))
    return values[-1]


def score(values):
    k = len(values)
    return sum(d * W[k-1-i] for i, d in enumerate(values))


def choices(values):
    """Drop one label, returning the change of the minimum by direct subtraction."""
    baseline = score(values)
    for i, v in enumerate(values):
        rest = values[:i] + values[i+1:]
        yield v, rest, v * W[len(rest)] + score(rest) - baseline


def support(labels):
    """A Python-integer bitset, relative to the minimum on these labels."""
    extend(len(labels))
    prev = {(): 1}
    for j in range(1, len(labels)+1):
        layer = {}
        for s in combinations(labels, j):
            bits = 0
            for _, rest, shift in choices(s):
                bits |= prev[rest] << shift
            layer[s] = bits
        prev = layer
    return prev[labels]


def count_and_example(d, *, quadratic=False):
    """Exact recursive counting, with the reversed order giving the upper cut."""
    k = length_for(d)

    def solve(values, target):
        if target == 0:
            return 1, values
        upper = score(values[::-1]) - score(values)
        if quadratic and len(values) == k:
            upper += (k-1)**2
        if target > upper:
            return 0, None
        total, example = 0, None
        for v, rest, shift in choices(values):
            if quadratic and len(values) == k:
                shift += (v-1)**2
            if shift > target:
                break
            count, suffix = solve(rest, target-shift)
            total += count
            if count and example is None:
                example = (v,) + suffix
        return total, example

    return solve(tuple(range(1, k+1)), d)


def difference_by_rank(rank):
    if rank >= FIRST + 1 - GAPS:
        return rank + GAPS - 1
    for k in range(3, 14):
        bits = support(tuple(range(k)))
        lo, hi = 0, delta(k)-1
        bits &= (1 << (hi+1)) - 1
        if bits.bit_count() < rank:
            continue
        while lo < hi:
            mid = (lo+hi) // 2
            if (bits & ((1 << (mid+1))-1)).bit_count() < rank:
                lo = mid+1
            else:
                hi = mid
        return lo
    raise RuntimeError("rank inconsistent with the verified gap count")


def show_difference(d):
    k = length_for(d)
    n = 2*k-1
    if d < 14:
        n = 4
    total, pi = count_and_example(d)
    print(f"d={d} multiplicity={total} valid_for_all_n>={n}")
    if pi is not None:
        row = tuple(range(2, n-k+2)) + tuple(n-k+1+i for i in pi)
        extend(n)
        assert permanent(1, row) == M[n] + d
        print("tail =", pi)
        print(f"n={n} b=1 row={row}")


def small_check():
    extend(13)
    table = defaultdict(list)
    for pi in permutations(range(1, 6)):
        d = score(pi) - score(range(1, 6))
        for n in (8, 9, 10):
            row = tuple(range(2, n-3)) + tuple(n-4+i for i in pi)
            actual = permanent(1, row) - M[n]
            assert actual == d + ((pi[0]-1)**2 if n == 8 else 0)
        table[d].append("".join(map(str, pi)))
    first = sorted(table)[:24]
    assert first[-1] == 236 and table[236] == ["15423", "21354"]
    assert all(len(table[d]) == 1 for d in first[:-1])
    assert delta(5) == 915 and delta(13) == 34_546_160
    for rank, d in enumerate(first, 1):
        assert difference_by_rank(rank) == d
        count, _ = count_and_example(d)
        assert count == len(table[d])
        print(rank, d, *table[d])
    print("n=8: 15423 -> 236, 21354 -> 237")
    assert count_and_example(35, quadratic=True) == (1, (3, 1, 2))
    assert count_and_example(38, quadratic=True) == (1, (3, 2, 1))
    assert count_and_example(236, quadratic=True)[0] == 1
    count, tail = count_and_example(FIRST-1, quadratic=True)
    assert count == 3 and count_and_example(FIRST-1)[0] == 0
    assert count_and_example(FIRST)[0] == 23
    extend(24)
    row = tuple(range(2, 13)) + tuple(i+12 for i in tail)
    assert permanent(1, row) == M[24] + FIRST-1
    print(f"n=24: d={FIRST-1}, count={count}, tail={tail}")
    # Check the ratio recurrence and monotonicity with exact integers.
    extend(5000)
    for j in range(3, 5001):
        if j <= 100:
            assert W[j] == sum(M[t] * M[j-t] for t in range(j+1))
        assert 4 * W[j-1] == (3-j) * M[j-1] + j * M[j]
        assert W[j] * W[j-2] < W[j-1]**2
    assert 1000*W[95] <= 3450*W[94] and 1000*W[5000] <= 3415*W[4999]
    print("small checks passed")


def seed_check(all_seeds):
    """Slower independent audit of the C++ bitsets with Python integer shifts."""
    extend(13)
    baseline = score(range(13))
    triples = [(0, 1, 2)]
    if all_seeds:
        triples = list(combinations(range(-4, 3), 3))
    for triple in triples:
        labels = triple + tuple(range(3, 13))
        offset = score(labels) - baseline
        bits = support(labels)
        if offset == 0:
            end = delta(13)
            below = bits & ((1 << end) - 1)
            missing = below ^ ((1 << end) - 1)
            assert below.bit_count() == 34_085_884 and missing.bit_length() == FIRST
            assert bits.bit_length() == 201_188_353
            left, right = FIRST, 186_922_707
            assert (bits >> (right+1)) & 1 == 0
        else:
            left, right = 54_000_000 - offset, 177_000_000 - offset
        mask = (1 << (right-left+1)) - 1
        assert ((bits >> left) & mask) == mask
        print(triple, "verified", left+offset, right+offset, flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--rank", type=int, help="one-based rank, then count witnesses")
    group.add_argument("--difference", type=int, help="stable multiplicity and one witness")
    group.add_argument("--audit", choices=("base", "all"), help="check 1 or 35 bitsets")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.rank is not None:
        if args.rank < 1:
            parser.error("ranks start at one")
        print("rank =", args.rank)
        show_difference(difference_by_rank(args.rank))
    elif args.difference is not None:
        if args.difference < 0:
            parser.error("differences must be nonnegative")
        show_difference(args.difference)
    elif args.audit:
        seed_check(args.audit == "all")
    else:
        small_check()


if __name__ == "__main__":
    main()
