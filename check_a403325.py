"""交叉核验 n=10,...,20：Bareiss 消元 + 前缀分支定界。
不读取 verify_a403325.py 或其结果。Python 3.9+，仅用标准库。
"""
from math import factorial


def bareiss(b, row):
    n = len(row)
    diagonals = [b] + row
    matrix = [[diagonals[j-i+1] if j >= i-1 else 0 for j in range(n)]
              for i in range(n)]
    previous, sign = 1, 1
    for k in range(n-1):
        if matrix[k][k] == 0:
            p = next((i for i in range(k+1, n) if matrix[i][k]), None)
            if p is None:
                return 0
            matrix[k], matrix[p] = matrix[p], matrix[k]
            sign = -sign
        pivot = matrix[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                numerator = pivot*matrix[i][j] - matrix[i][k]*matrix[k][j]
                matrix[i][j], rem = divmod(numerator, previous)
                if rem:
                    raise ArithmeticError("Bareiss division")
        previous = pivot
    return sign*matrix[-1][-1]


def bound(n, b, powers, prefix, available):
    """固定前 r 条对角线；一次项精确排序，二次及更高项取绝对值界。"""
    r = len(prefix)
    m = n-r
    g = [1]
    for _ in range(n):
        g.append(sum(x*y for x, y in zip(prefix, reversed(g))))

    weights = []
    for i in range(r+1, n+1):
        k = n-i
        square = sum(g[j]*g[k-j] for j in range(k+1))
        weights.append(powers[i-1]*square)
    linear_max = g[n] + sum(x*y for x, y in zip(sorted(weights), available))
    if 2*(r+1) > n:
        return linear_max, weights

    # kernel[k] = [z^(r+1+k)] |g| E，E = max(available) b^r z^(r+1)/(1-bz)。
    first = available[-1]*abs(powers[r])
    kernel = []
    last = 0
    for k in range(m):
        last = b*last + first*abs(g[k])
        kernel.append(last)
    upper = list(map(abs, g))
    for i in range(r+1, n+1):
        upper[i] += sum(kernel[k]*upper[i-r-1-k] for k in range(i-r))
    error = upper[n] - abs(g[n]) - sum(kernel[k]*abs(g[m-1-k]) for k in range(m))
    if error < 0:
        raise ArithmeticError("negative majorant")
    return linear_max + error, None


def search(n):
    N = n+1
    row = [i//2+1 if i % 2 else n-i//2 for i in range(n)]
    b_star = N
    if n == 10:
        b_star, row[0] = row[0], N
    if sorted([b_star] + row) != list(range(1, N+1)):
        raise ValueError("not a permutation")
    target = bareiss(b_star, row)
    count = nodes = winners = 0

    def visit(b, powers, prefix, available):
        nonlocal nodes, count, winners
        nodes += 1
        upper, exact_weights = bound(n, b, powers, prefix, available)
        if upper < target:
            count += factorial(len(available))
        elif exact_weights is not None:
            if upper != target or len(set(exact_weights)) != len(available):
                raise ArithmeticError("unexpected value or tie", n, b, prefix)
            # 排序给出此节点的唯一最优补全，核实正是起初的矩阵。
            order = sorted(range(len(available)), key=exact_weights.__getitem__)
            tail = [0]*len(available)
            for i, x in zip(order, available):
                tail[i] = x
            r = len(prefix)
            if b != b_star or tail != row[r:] or prefix != [powers[i]*row[i] for i in range(r)]:
                raise ArithmeticError("unexpected witness")
            count += factorial(len(available))
            winners += 1
        else:
            p = powers[len(prefix)]
            for j, x in enumerate(available):
                visit(b, powers, prefix + [p*x], available[:j] + available[j+1:])

    for b in range(1, N+1):
        powers = [(-b)**i for i in range(n)]
        visit(b, powers, [], [x for x in range(1, N+1) if x != b])
    if winners != 1 or count != factorial(N):
        raise ArithmeticError("incomplete search", n, winners, count)
    print(n, target, b_star, nodes, count, winners, flush=True)


if __name__ == "__main__":
    print("n max_det b nodes covered_permutations maximizers")
    for order in range(10, 21):
        search(order)
