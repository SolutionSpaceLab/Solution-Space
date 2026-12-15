# Solution Space

Lean 4 proofs for OEIS A202674, A403164, A402918, A331474, A403325 and A403329

Hudi He · December 2026

Each sequence has an independent development in Lean 4.19.0 with Mathlib v4.19.0. The six A403325 modules build on the same matrix definition.

## A202674 · Unit-circle zeros

[Clark Kimberling's matrix](https://oeis.org/A202674) gives a polynomial for each antidiagonal. Peter Bala conjectured that all its complex roots have modulus one. In [A202674.lean](A202674.lean), `A202674.row` uses zero-based matrix indices. The theorem `A202674.unit_circle` follows from a finite-difference identity and Cauchy–Schwarz. The paper treats the multiplicities separately.

## A403164 · Permutations avoiding 123 with increasing cycles

[Ayman Sulaiman Al Adawi's conjecture](https://oeis.org/A403164) gives the ordinary generating function for these permutations. In [A403164.lean](A403164.lean), `Increasing123.a403164` counts permutations on `Fin n`. Each cycle is read from its least element in the direction of the permutation. The argument removes the cycle containing the minimum and sums a weighted recurrence.

- `Increasing123.sqrt_exists_unique` specifies the square root with constant term one.
- `Increasing123.A403164` proves the power series identity after clearing denominators.
- `Increasing123.A403164_iff` shows that this identity determines every coefficient.
- `Increasing123.A403164_formula` proves the displayed generating function in the fraction field.

The paper also gives a combinatorial refinement by the number of 3-cycles. The formalization proves the total count.

## A402918 · Area of right-angle spirolaterals

[Brooklyn Appling's conjectures](https://oeis.org/history/view?seq=A402918&v=11) concern the area of a lattice walk with repeated step lengths `1, …, k` and a left turn after each step. Each unit cell counts once if its center has nonzero winding. For example, at `k = 5`, 49 cells have winding one and 8 have winding two, giving 57 cells.

[A402918.lean](A402918.lean) computes signed crossings of an eastward ray during the walk. Replacing consecutive turns by rectangle boundaries shows why the cells with nonzero winding form a union of rectangles. The proof counts that union separately for each allowed residue of `k` modulo four.

- `A402918.count` starts the sequence at index one and sets the constant term to zero.
- `A402918.area_formula` proves the three quadratic formulas in the original index.
- `A402918.generating_function` proves the exact identity in the ring of formal power series over the rationals. The third difference with stride three vanishes at every positive index, so only degrees one through nine contribute to the numerator.

## A331474 · Hankel determinants of alternating binomial sums

[Paul Barry's conjecture](https://oeis.org/history/view?seq=A331474&v=9) concerns the Hankel transform of [A331473](https://oeis.org/history/view?seq=A331473&v=16). In [A331474.lean](A331474.lean), `moment` is the alternating binomial sum and `hankel n` is the determinant of the matrix of moments with both indices running from zero to $n$.

$$
\sum_{n\ge 0} H_n x^n =
\frac{1+3x+16x^2-8x^3+36x^4-12x^5+x^6-x^7}{(1+7x^2+x^4)^2}.
$$

- `A331474.reduction` uses two changes of polynomial basis and orthogonality to reduce the determinant to three rows and three columns.
- `A331474.fibonacci_even` and `A331474.fibonacci_odd` express the two subsequences in terms of Fibonacci numbers. `A331474.hankel_ne_zero` proves that every determinant is nonzero. By `A331474.signs`, the signs repeat in the order $+,+,-,-$ starting at $H_1$.
- `A331474.recurrence` gives an order-eight recurrence. `A331474.generating_function` proves the displayed identity in the ring of formal power series over the rationals.
- `A331474.minimal_recurrence` proves that every homogeneous linear recurrence with constant rational coefficients has order at least eight, even if it only holds from some index onward.

## A403325 · Maximum determinants and unique maximizers

For an upper Hessenberg–Toeplitz matrix of order $n$, assign the numbers $1,\ldots,n+1$ once each to the subdiagonal and the entries of the first row. [Stefano Spezia's A403325](https://oeis.org/history/view?seq=A403325&v=25) asks for the maximum signed determinant. Fatih Sik recorded the maximizing pattern for $11\le n\le16$. [Devin Liu](https://doi.org/10.5281/zenodo.25125745) conjectured the following formula for every $n\ge11$.

$$
a(n)=(n+1)^n [z^n]\frac{(1-z)^2(1+z)}{1-\left(2-\frac{1}{n+1}\right)z+z^3}.
$$

The proof establishes the formula and uniqueness. The subdiagonal must be $n+1$ and the first row must alternate between the largest and smallest unused entries, starting with $n,1,n-1,2,\ldots$. At $n=10$ exchanging the subdiagonal and main diagonal gives the unique maximizer.

- [A403325.lean](A403325.lean) starts from the matrix determinant. `A403325.attained` establishes that the proposed row attains the formula. `A403325.unique_maximum` proves the upper bound and characterizes equality. `A403325.order_ten` handles the exceptional order.
- The [Chinese proof](A403325.md) uses rational generating functions to compare the remaining candidates at large orders. The formal proof uses growth inequalities for the recurrences and verifies its own certificates.
- [verify_a403325.py](verify_a403325.py) checks the interval and polynomial certificates from the written proof using exact arithmetic. [check_a403325.py](check_a403325.py) independently uses branch and bound and fraction-free elimination at orders 10 through 20.

### A403325 · The second value, stable ranks and asymptotics

Write $M_n$ and $S_n$ for the largest and second-largest determinants. For every $n\ge 11$, exchanging the last and third-to-last entries of the maximizing first row gives the unique runner-up. The exact gap is

$$
M_n-S_n=(2n^2-4n-3)(n+1)^{n-3}.
$$

- [A403325Gap.lean](A403325Gap.lean) proves the runner-up formula and uniqueness (`unique_second`), the strict top five (`five_in_order`) and eventual stability of any fixed number of leading ranks (`stable_ranks`).
- [A403325Classes.lean](A403325Classes.lean) groups competitors by the first parameter that differs from the maximum. `Classes.unique_class` and `Classes.class_order` identify and compare the class maxima. [A403325ClassCert.lean](A403325ClassCert.lean) supplies the finite certificates.
- [A403325Asymptotics.lean](A403325Asymptotics.lean) gives explicit error bounds and the limit below, with $\varphi=(1+\sqrt 5)/2$. If $L_n$ counts consecutive ranks from the top without ties, `Rates.all_orders` bounds the lower limit of $\log L_n/(\sqrt n\log n)$ by $1/2$ from below. Along orders with $n+1$ prime, `Rates.prime_orders` gives the same lower bound with denominator $n\log n$.

$$
\lim_{n\to\infty}(n+1)\varphi^n\frac{M_n-S_n}{M_n}
=2\sqrt5\,\exp(\varphi^2/\sqrt5).
$$

- [A403325Fixed.lean](A403325Fixed.lean) proves that the best determinant with fixed first deviation $r$, divided by $M_n$, tends to $\exp(-\varphi^{-(r+1)}/\sqrt5)$. Index zero denotes the subdiagonal, followed by the first row from left to right. The limiting fractions for $r=0$ and $r=1$ are about 75.85% and 84.30%.

## A403329 · The last missing difference above the minimum permanent

[Read the paper](A403329/A403329.pdf) · [LaTeX](A403329/A403329.tex) · [OEIS A403329](https://oeis.org/history/view?seq=A403329&v=22)

Assign $1,\ldots,n+1$ to the subdiagonal and first row of an upper Hessenberg–Toeplitz matrix. At each order, subtract the minimum permanent from every permanent. For each fixed nonnegative difference the number of assignments eventually stabilizes.

Exactly **460,276** differences have stable multiplicity zero. The largest, **14,265,644**, occurs three times at order 24 and disappears at order 25. Each larger difference occurs at every sufficiently large order. At every order from 9 on, the first 23 distinct values have one witness each and the 24th has two, at difference 236.

- [A403329.lean](A403329.lean) starts with the matrix permanent. It proves the exact stabilization threshold for the multiplicities (`sharp_threshold`), the corresponding result for leading ranks (`sharp_ranks`) and the first tie (`first_tie`, `sharp_eight`).
- [A403329Coverage.lean](A403329Coverage.lean) proves the induction that extends finite interval checks to arbitrary lengths. [A403329Ratios.lean](A403329Ratios.lean) proves the required bounds on the convolution weights. In [A403329LastGap.lean](A403329LastGap.lean), `A403329.Coverage.last_missing` takes the interval table conditions and the absence of the target among 13-letter permutations as explicit hypotheses.
- [coverage.cpp](A403329/coverage.cpp) generates and verifies the finite data, including all 35 initial alphabets, closure at length 166 and a six-block cycle for the multiplicity lower bound. [spectrum.py](A403329/spectrum.py) checks ranks, boundary cases and the initial bitsets independently. The paper gives the analytic estimates for cumulative and peak multiplicities.

The paper relates the suffix statistic to [Bunel Horriere’s loss polynomial](https://doi.org/10.5281/zenodo.25155059) and credits [AlyciaBHZ’s inversion-rank counting method](https://github.com/the-omega-institute/trureturing-research/issues/24). Section 1 cites earlier proofs of the minimum.

### Weighted permutation scores

The [follow-up preprint](A403329/WeightedPermutationScores/WeightedPermutationScores.pdf) gives a criterion for general strictly increasing integer weights. Suppose that after subtracting the first weight, the ratios of consecutive positive weights are bounded above. The permutation scores then attain every sufficiently large integer exactly when the successive weight differences have gcd one. In this case, for each fixed polynomial, the representation count exceeds its value at every sufficiently large target once the length is large enough for that target.

The [LaTeX source](A403329/WeightedPermutationScores/WeightedPermutationScores.tex) and [Lean statements](A403329/WeightedPermutationScores/lean/A403329TheoremA.lean) accompany the paper. The 97 modules have a [separate verification procedure](A403329/WeightedPermutationScores/README.md#reproduction).

## Reproduce the proofs

Install [elan](https://github.com/leanprover/elan) and Git. Run the following in this directory. The first two commands obtain the dependencies and their build cache.

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true A202674.lean
lake env lean -DwarningAsError=true A403164.lean
lake env lean -DwarningAsError=true A402918.lean
lake env lean -DwarningAsError=true A331474.lean
lake build A403325
lake build A403329
```

The two build commands compile the A403325 and A403329 modules in dependency order. The first four sequences and the A403325 theorems `coefficient_formula`, `attained`, `Rates.relative_asymptotic` and `Rates.Fixed.retention` use only `propext`, `Classical.choice` and `Quot.sound`. The extremal classifications and the two bounds on tie-free ranks also use `Lean.ofReduceBool` through `native_decide`. Lean recomputes the A403325 certificates from the sources. The A403329 stabilization, first-tie and conditional coverage theorems use only the three standard axioms listed above.

## Independent finite checks

The scripts use the Python 3.9+ standard library.

```sh
python check_a202674.py 200
python check_a403164.py --through 15
python check_a402918.py --terms 600 --pointwise 46
python check_a331474.py 128
python verify_a403325.py
python check_a403325.py
```

The first script uses exact Sturm counts after a Cayley transform. The second enumerates all 123-avoiders, checks the split by the number of 3-cycles and cross-checks against exhaustive enumeration of all permutations through size nine. At size fifteen it gives 6435 + 6457 + 1172 = 14064.

The third script sweeps across horizontal edges of the original walk and compares the resulting cell counts with both formulas. It also checks each cell's winding independently by tracking quadrant changes in the first 46 terms.

The fourth script computes each Hankel determinant independently by fraction-free elimination. It compares the results through index 128 with the coefficients of the proposed generating function and also checks the published OEIS terms.

For A403329, use a C++20 compiler and Python 3.10 or later. The last command checks all 35 starting alphabets with Python integer bitsets.

```sh
g++ -std=c++20 -O3 A403329/coverage.cpp -o coverage
./coverage
python3 A403329/spectrum.py
python3 A403329/spectrum.py --audit all
```

## Licenses

Copyright © 2026 Hudi He.

- Original Lean proofs, C++ programs and Python scripts are available under the [MIT License](LICENSE-CODE).
- Papers, LaTeX sources, proof explanations and research notes, including this README and [the A403325 notes](A403325.md), are licensed under [Creative Commons Attribution-ShareAlike 4.0 International](https://creativecommons.org/licenses/by-sa/4.0/).
- Adapted OEIS definitions and data retain their [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) terms and the attributions below.

## Sources and AI assistance

The definitions follow [A202674](https://oeis.org/A202674), [A403164](https://oeis.org/A403164), [A402918](https://oeis.org/A402918), [A331473](https://oeis.org/A331473), [A331474](https://oeis.org/A331474), [A403325](https://oeis.org/A403325) and [A403329](https://oeis.org/A403329), The OEIS Foundation Inc., [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Indexing and notation have been adapted for Lean. OpenAI GPT and Codex assisted in developing the arguments, writing the formal proofs and preparing the checks. Hudi He reviewed the proofs of A202674 and A403164. OpenAI Codex generated the arguments, Lean proofs and numerical checks for A402918, A331474, A403325 and A403329. For A403329, Codex also drafted the paper and a separate Codex session reviewed the mathematics and computations.
