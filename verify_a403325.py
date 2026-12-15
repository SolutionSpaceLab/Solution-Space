"""A403325 的有限证书。Python 3.9+，仅用标准库，直接运行 python verify_a403325.py。
所有判定均用整数或有理数。下标从 0 开始，幂级数列表包含常数项。
"""
from collections import Counter
from fractions import Fraction as F
from math import comb


R = F(25, 16)


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def difference(a, b):
    out = a + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        out[i] -= x
    return out


def series(num, den, end):
    """返回 num/den 的 0 至 end 次系数。"""
    require(den[0] == 1)
    g = []
    for i in range(end+1):
        v = num[i] if i < len(num) else 0
        g.append(v - sum(x*y for x, y in zip(den[1:], reversed(g))))
    return g


def inverse(a):
    """a 为 A 的非常数项，返回 1/(1-A) 的开头。"""
    return series([1], [1] + [-x for x in a], len(a))


def zigzag(n, b):
    pool = [a for a in range(1, n+2) if a != b]
    row = [pool.pop(-1 if i % 2 == 0 else 0) for i in range(n)]
    return inverse([x*(-b)**i for i, x in enumerate(row)])


def swap_terms(n, first, second):
    """分解 b 与主对角线互换的差值，使用未归一化的整系数。"""
    N = n+1
    h = product(first, second)
    diagonal = -h[n-1]
    rest = 0
    for i in range(1, n):
        x = n-i//2 if i % 2 == 0 else (i+1)//2
        rest += x*((-N)**i - (-n)**i)*h[n-1-i]
    require(diagonal + rest == first[n]-second[n], "swap", n)
    print("swap n =", n, "diagonal =", diagonal, "other terms =", rest)


# 第一部分，10 <= n <= 59。把整数区间中所有选择都纳入，允许区间内重复。
def finite_boxes(n, b, target, stats):
    N = n+1
    powers = [(-2*b)**i for i in range(n)]
    priority = [16**i * 25**(n-1-i) for i in range(n)]
    cutoff = target << n

    def visit(low, high):
        # 在 z 换成 2N z 后，下面三个列表都是整数。
        center = [(x+y)*p for x, y, p in zip(low, high, powers)]
        error = [(y-x)*abs(p) for x, y, p in zip(low, high, powers)]
        if low[0] >= 4 and min(inverse(difference(center, error))) >= 0:
            stats["positive"] += 1
            return

        g = [abs(v) for v in inverse(center)]
        q = product([0] + error, g)[:n+1]
        upper = series(g, [1] + [-x for x in q[1:]], n)
        if upper[n] < cutoff:
            stats["small"] += 1
            return

        j = max(range(n), key=lambda i: (high[i]-low[i])*priority[i])
        require(low[j] < high[j], "uncovered", n, b, low)
        mid = (low[j]+high[j]) // 2
        left, right = high.copy(), low.copy()
        left[j], right[j] = mid, mid+1
        visit(low, left)
        visit(right, high)

    visit([1]*n, [N-1 if b == N else N]*n)


def finite_orders():
    stats = Counter()
    for n in range(10, 60):
        N = n+1
        rows = [zigzag(n, N-j) for j in range(3)]
        if n in (10, 11):
            swap_terms(n, rows[0], rows[1])
        winner = 1 if n == 10 else 0
        target = rows[winner][n]
        coarse = inverse([N*(N-3)**i if i % 2 == 0 else 0 for i in range(n)])
        require(target > coarse[n], "coarse", n)
        for j, row in enumerate(rows):
            b = N-j
            if j != winner:
                require(target > row[n], "winner", n, b)
            require(row[1] >= N-1 and row[2] - b*b >= -3*N)
            for k in range(3, n+1):
                require(3*(row[k] - b*b*row[k-2]) > N**k, "C", n, b, k)
            finite_boxes(n, b, target, stats)
        if n in (10, 11, 16, 17, 18):
            print("n =", n, "max =", target, "b =", N-winner)
    print("n = 10..59, 150 roots:", dict(stats))


# 第二部分，任意 0 <= u_i <= 1（符号由奇偶性决定）的统一二分证书。
# 输入为带符号的 A_i 的上下端点乘 S，未列出的坐标取完整区间。
S = 4096
P = 8
T = 11*S//8


def unbounded_positive(low):
    """F 的 0 至 P 阶后接公比 11/8 的尾部。列表下标 k 的值放大 S^k。"""
    if low[0] < S//4:
        return False
    length = len(low)
    end = P+length+4
    a = low + [-S*(i % 2) for i in range(length, end)]
    scaled = [x*S**i for i, x in enumerate(a)]
    f = inverse(scaled[:P])
    if min(f) < 0:
        return False
    rem = []
    for k in range(P+1, end+1):
        next_f = T*f[-1]
        value = sum(x*y for x, y in zip(scaled, reversed(f))) - next_f
        if value < 0:
            return False
        rem.append(value)
        f.append(next_f)
    # 最后两项分别与各自前两阶相比。还原比例时要乘 S^2。
    return rem[-1] >= S*S*rem[-3] and rem[-2] >= S*S*rem[-4]


def unbounded_small(low, high):
    """L 为中点逆级数的 P 阶截断，检查 |1-(1-A)L| 在 1/R 的上界。"""
    last = len(low)+P
    end = last+2
    lower = low + [-S*(i % 2) for i in range(len(low), end)]
    upper = high + [S*(1-i % 2) for i in range(len(high), end)]
    # 长度为 k 的项放大 (2S)^k，吸收中点分母。
    scale = 2*S
    center = [(x+y)*scale**i for i, (x, y) in enumerate(zip(lower, upper))]
    width = [(y-x)*scale**i for i, (x, y) in enumerate(zip(lower, upper))]
    ell = inverse(center[:P])
    absolute = list(map(abs, ell))
    # 以 D = 2S R 为公分母的底。最后两阶分别代表两个等比尾和。
    D = scale*25//16
    total = 0
    for k in range(1, end+1):
        offset = 0 if k <= P else abs(sum(x*y for x, y in zip(center[k-1::-1], ell)))
        radius = sum(x*y for x, y in zip(width[k-1::-1], absolute))
        factor = 25**2 - 16**2 if k <= last else 25**2
        total = D*total + (offset+radius)*factor
    return total <= (25**2 - 16**2)*D**end


def infinite_boxes():
    fib = inverse([1 if i % 2 == 0 else 0 for i in range(P)])
    require(all(fib[k] <= R**k for k in range(P+1)))
    stats = Counter()

    def visit(low, high, depth):
        if unbounded_positive(low):
            stats["positive"] += 1
        elif unbounded_small(low, high):
            stats["small"] += 1
        else:
            m = len(low)
            lo = low + [-S*(m % 2)]
            hi = high + [S*(1-m % 2)]
            i = max(range(m+1), key=lambda j: (hi[j]-lo[j])*16**j*25**(m-j))
            require(hi[i] > lo[i] and (hi[i]-lo[i]) % 2 == 0, "grid too coarse", low, high)
            mid = (lo[i]+hi[i])//2
            size = max(m, i+1)
            left, right = hi[:size], lo[:size]
            left[i] = right[i] = mid
            visit(lo[:size], left, depth+1)
            visit(right, hi[:size], depth+1)
            return
        stats["max_depth"] = max(depth, stats["max_depth"])
        stats["max_prefix"] = max(len(low), stats["max_prefix"])

    visit([0], [S], 0)
    print("All orders, one continuous root:", dict(stats))


# 第三部分，q 在 [0,1/60] 上的多项式证书。Q 的元组按 q 的幂升序存储。
class Q:
    def __init__(self, *coefficients):
        self.c = coefficients

    def __add__(self, other):
        return Q(*difference(list(self.c), [-x for x in polynomial(other).c]))

    __radd__ = __add__

    def __neg__(self):
        return Q(*(-x for x in self.c))

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        return Q(*product(self.c, polynomial(other).c))

    __rmul__ = __mul__

    def __pow__(self, exponent):
        out = 1
        for _ in range(exponent):
            out = self*out
        return out


def polynomial(x):
    return x if isinstance(x, Q) else Q(x)


def positive(x):
    """60^m (1+t)^m x(t/(60(1+t))) 的每个系数严格为正，包括首尾。"""
    c = polynomial(x).c
    m = len(c)-1
    for j in range(m+1):
        v = sum(c[i]*60**(m-i)*comb(m-i, j-i) for i in range(j+1))
        require(v > 0, "polynomial", c, j, v)


def rational_pair(q, j):
    d = 1-j*q
    if j == 3:
        return (product([1, 0, -d*d], [1, -1]),
                product([1, -1, -d*d], [1, -1]))
    num = [1, -d, -d*d, d**3]
    if j == 0:
        return num, [1, q-2, 0, 1]
    den = [1, -1-d, d-d*d+q*d, d**3]
    tail = [0]*(2*j+1) + [-q*d**(2*j), q*d**(2*j+1)]
    return num, difference(den, tail)


def shifted(num, den, k):
    """去掉前 k 项后的新分子，分母仍为 den。"""
    head = series(num, den, k-1)
    residual = difference(num, product(head, den))
    for v in residual[:k]:
        require(not any(polynomial(v).c), "shift", k)
    return residual[k:]


def positive_tail(num, den, k, copies=1, lower=0):
    u = shifted(num, den, k)
    divisor = [1, -R] if copies == 1 else [1, -2*R, R*R]
    coeff = series(u, divisor, len(u))
    for v in coeff:
        positive(v-lower)
    if copies == 2:
        positive(coeff[-1] - R*coeff[-2])


def rational_certificates():
    q = Q(0, 1)
    num0, den0 = rational_pair(q, 0)
    for j in range(4):
        num, den = rational_pair(q, j)
        for v in series(den, [1, -R], len(den)-1)[1:]:
            positive(-v)
        if j < 3:
            d = 1-j*q
            c = product(num, [1, 0, -d*d])
            start = series(c, den, 2)
            require(not any(polynomial(start[1] - (1-q if j == 0 else 1)).c))
            expected = -3*q + q*q if j == 0 else 1-d*d-d*q
            require(not any(polynomial(start[2]-expected).c))
            positive_tail(c, den, 3, lower=F(1, 3))
        if j:
            delta = difference(product(num0, den), product(num, den0))
            divided = []
            for v in delta:
                c = polynomial(v).c
                require(c[0] == 0, "divisibility")
                divided.append(Q(*(c[1:] or (0,))))
            positive_tail(divided, product(den0, den), 12, copies=2)

    positive_tail(product(num0, [1, -R]), den0, 9)
    num, den = rational_pair(F(1, 60), 0)
    require(series(num, den, 60)[60] > R**60)
    print("q in [0,1/60]: 4 denominators, 3 C tails, 3 comparisons, growth OK")


def check_rational_form():
    """再用原递推核对有理式的下标和归一化。"""
    for n in (10, 11, 17, 60, 100):
        N = n+1
        for j in range(4):
            b = N-j
            num, den = rational_pair(F(1, N), j)
            coeff = series(num, den, n)
            if j == 3:
                direct = inverse([N*b**i if i % 2 == 0 else 0 for i in range(n)])
            else:
                direct = zigzag(n, b)
            require(all(x*N**k == direct[k] for k, x in enumerate(coeff)), "index", n, j)
    print("Rational forms vs. original recurrence: n = 10, 11, 17, 60, 100 OK")


if __name__ == "__main__":
    check_rational_form()
    rational_certificates()
    infinite_boxes()
    finite_orders()
    print("PASS")
