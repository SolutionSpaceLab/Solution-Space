# Lean 4 proofs for OEIS A202674, A403164 and A402918

Hudi He · December 2026

Each Lean file starts from a finite definition and proves a statement for all sizes. The files are independent. They use Lean 4.19.0 and Mathlib v4.19.0.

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

## Reproduce the proofs

Install [elan](https://github.com/leanprover/elan) and Git. Run the following in this directory. The first two commands obtain the dependencies and their build cache.

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true A202674.lean
lake env lean -DwarningAsError=true A403164.lean
lake env lean -DwarningAsError=true A402918.lean
```

Alternatively, copy any Lean file to an existing Mathlib v4.19.0 project and run its command there. The final axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.

## Independent finite checks

The scripts use the Python 3.9+ standard library.

```sh
python check_a202674.py 200
python check_a403164.py --through 15
python check_a402918.py --terms 600 --pointwise 46
```

The first script uses exact Sturm counts after a Cayley transform. The second enumerates all 123-avoiders, checks the split by the number of 3-cycles and cross-checks against exhaustive enumeration of all permutations through size nine. At size fifteen it gives 6435 + 6457 + 1172 = 14064.

The third script sweeps across horizontal edges of the original walk and compares the resulting cell counts with both formulas. It also checks each cell's winding independently by tracking quadrant changes in the first 46 terms.

## Sources and AI assistance

The definitions follow [A202674](https://oeis.org/A202674), [A403164](https://oeis.org/A403164) and [A402918](https://oeis.org/A402918), The OEIS Foundation Inc., [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Indexing and notation have been adapted for Lean. OpenAI GPT and Codex assisted in developing the arguments, writing the formal proofs and preparing the checks. Hudi He reviewed the proofs of A202674 and A403164. OpenAI Codex generated the argument, Lean proof and numerical checks for A402918.
