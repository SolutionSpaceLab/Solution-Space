"""从题给的 M 直接算系数，经 Cayley 变换和整数 Sturm 链核对有限多个 n。

用法: python check_a202674.py [最大 n]   (默认 200，需 Python 3.9+)
只使用标准库。系数表除原始 a_k 外均按降幂排列。
"""

from argparse import ArgumentParser
from math import comb, gcd


def entry(i, j):
    return sum((2 * i - 2 * r + 1) * (2 * j - 2 * r + 1)
               for r in range(1, min(i, j) + 1))


def row(n):
    return [entry(n + 1 - k, k + 1) for k in range(n + 1)]


def cayley(a):
    """按齐次 Horner 法求 (y-i)^n R((y+i)/(y-i))，分别存实部、虚部。"""
    real, imag = [a[-1]], [0]
    for d, c in enumerate(reversed(a[:-1]), 1):
        # 第 d 步把前一步的多项式乘 y+i，再加 c (y-i)^d。
        next_real, next_imag = real + [0], imag + [0]
        for j in range(d):
            next_real[j + 1] -= imag[j]
            next_imag[j + 1] += real[j]
        for j in range(d + 1):
            component = next_imag if j % 2 else next_real
            component[j] += (1, -1, -1, 1)[j % 4] * c * comb(d, j)
        real, imag = next_real, next_imag
    if any(imag) or real[0] != sum(a) or real[0] <= 0:
        raise ArithmeticError("Cayley 变换的实性或首项检查失败")
    return real


def negative_remainder(f, g):
    """求 -rem(f,g) 的正倍数。用正首项除式做伪除法，保留 Sturm 符号。"""
    divisor = g if g[0] > 0 else [-v for v in g]
    rem = f[:]
    while rem and len(rem) >= len(divisor):
        lead = rem[0]
        rem = [divisor[0] * v for v in rem]
        for j, coeff in enumerate(divisor):
            rem[j] -= lead * coeff
        while rem and rem[0] == 0:
            rem.pop(0)
    content = gcd(*rem)
    return [-v // content for v in rem] if rem else []


def changes(values):
    nonzero = [v for v in values if v]
    return sum((u < 0) != (v < 0) for u, v in zip(nonzero, nonzero[1:]))


def positive_root_count(poly):
    """Sturm 定理给出 (0,+∞) 上的不同根数。此处 poly(0) 非零。"""
    degree = len(poly) - 1
    if degree == 0:
        return 0
    f = poly
    g = [c * (degree - j) for j, c in enumerate(poly[:-1])]
    at_zero, at_infinity = [f[-1]], [f[0]]
    while g:
        at_zero.append(g[-1])
        at_infinity.append(g[0])
        f, g = g, negative_remainder(f, g)
    return changes(at_zero) - changes(at_infinity)


def check(n):
    a = row(n)
    if a != a[::-1] or a[0] != 2 * n + 1:
        raise ArithmeticError(f"n={n} 原始系数检查失败")
    p = cayley(a)
    multiplicity = 0
    while p[-1] == 0:
        p.pop()
        multiplicity += 1
    if len(p) % 2 == 0 or any(p[1::2]):
        raise ArithmeticError(f"n={n} 除去 y 的因子后仍有奇次项")
    # P(y) = y^multiplicity W(y^2)。W 的每个正根给出两个不同的实 y。
    w = p[::2]
    count = positive_root_count(w)
    if 2 * count + multiplicity != n or multiplicity != (0, 1, 2, 1)[n % 4]:
        raise ArithmeticError(f"n={n}, mult(-1)={multiplicity}, positive={count}")
    if n <= 6:
        print(f"n={n}, a={a}, mult(-1)={multiplicity}, W={w}, positive={count}")
    return multiplicity


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("max_n", nargs="?", default=200, type=int)
    args = parser.parse_args()
    if args.max_n < 0:
        parser.error("最大 n 须非负")
    counts = [0, 0, 0]
    for n in range(args.max_n + 1):
        counts[check(n)] += 1
    print(f"PASS 0 <= n <= {args.max_n}. Counts for mult(-1) = 0, 1, 2: {counts}")
