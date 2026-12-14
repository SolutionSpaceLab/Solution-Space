"""Check the A331474 conjecture offline with exact integers (Python 3.9+).

Run 'python check_a331474.py' or supply the largest Hankel index, e.g.
'python check_a331474.py 100'. Each H_n uses a fresh (n+1)-by-(n+1)
matrix of the defining alternating sums. The second computation multiplies
formal power series to extract the proposed coefficients.

The two reference lists below reproduce the OEIS data, starting at index 0.
Paul Barry, A331473 (revision 16) and A331474 (revision 9), OEIS Foundation.
https://oeis.org/A331473/b331473.txt
https://oeis.org/A331474/b331474.txt
OEIS data license: https://creativecommons.org/licenses/by-sa/4.0/
"""

import argparse
from math import comb


OEIS_B = (
    1, 3, 12, 44, 166, 626, 2377, 9063, 34695, 133265, 513381, 1982763,
    7674937, 29767223, 115655452, 450067268, 1753894162, 6843602438,
    26734398172, 104548010228, 409243597192, 1603372802888, 6286998311062,
    24670701224714, 96877958811586, 380673221064366,
)
OEIS_H = (
    1, 3, 2, -50, -43, 535, 487, -4983, -4654, 43174, 40919, -357743,
    -342287, 2875755, 2769818, -22615130, -21889027, 174913543, 169936759,
    -1335320799, -1301209414, 10087636558, 9853833647, -75551725535,
    -73949216543, 561774270675, 550790510642, -4151593378178,
)


def moment(n: int) -> int:
    return sum((-1) ** (n - k) * comb(2 * k + 2, k) for k in range(n + 1))


def determinant(matrix: list[list[int]]) -> int:
    """Bareiss elimination with row swaps, consuming a nonempty square matrix."""
    size = len(matrix)
    previous = sign = 1
    for k in range(size - 1):
        if matrix[k][k] == 0:
            for i in range(k + 1, size):
                if matrix[i][k]:
                    matrix[k], matrix[i] = matrix[i], matrix[k]
                    sign = -sign
                    break
            else:
                return 0
        pivot_row = matrix[k]
        pivot = pivot_row[k]
        for i in range(k + 1, size):
            row = matrix[i]
            factor = row[k]
            for j in range(k + 1, size):
                value = pivot * row[j] - factor * pivot_row[j]
                row[j], remainder = divmod(value, previous)
                if remainder:
                    raise ArithmeticError(f"Inexact division at step {k}, entry ({i}, {j})")
            row[k] = 0
        previous = pivot
    return sign * matrix[-1][-1]


def conjectured_coefficients(limit: int) -> list[int]:
    numerator = (1, 3, 16, -8, 36, -12, 1, -1)
    q = (1, 0, 7, 0, 1)
    denominator = [0] * (2 * len(q) - 1)
    for i, a in enumerate(q):
        for j, b in enumerate(q):
            denominator[i + j] += a * b

    # Solve [x^n] Q(x)^2 H(x) = [x^n] numerator, using Q(0) = 1.
    coefficients = []
    for n in range(limit + 1):
        term = numerator[n] if n < len(numerator) else 0
        for k in range(1, min(n + 1, len(denominator))):
            term -= denominator[k] * coefficients[n - k]
        coefficients.append(term)
    return coefficients


def check(label: str, n: int, actual: int, expected: int) -> None:
    if actual != expected:
        raise ValueError(f"{label} at n={n}: computed {actual}, expected {expected}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Check the original A331474 Hankel determinants.")
    parser.add_argument("limit", nargs="?", type=int, default=64,
                        help="largest index n to check, inclusive (default 64)")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    moments = [moment(n) for n in range(2 * args.limit + 1)]
    for n, expected in enumerate(OEIS_B[:len(moments)]):
        check("A331473", n, moments[n], expected)

    coefficients = conjectured_coefficients(args.limit)
    for n, coefficient in enumerate(coefficients):
        hankel = [moments[i:i + n + 1] for i in range(n + 1)]
        value = determinant(hankel)
        check("Hankel determinant vs. generating function", n, value, coefficient)
        if n < len(OEIS_H):
            check("A331474", n, value, OEIS_H[n])

    print(f"PASS: defining determinants equal the GF coefficients for 0 <= n <= {args.limit}.")
    print(f"OEIS matches: A331473, {min(len(moments), len(OEIS_B))} terms; "
          f"A331474, {min(len(coefficients), len(OEIS_H))} terms.")
    print(f"H_{args.limit} = {coefficients[-1]}")


if __name__ == "__main__":
    main()
