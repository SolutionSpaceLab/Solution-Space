# A gcd criterion for cofiniteness of weighted permutation scores

Hudi He · 16 December 2026 · Version 1.0.0

[Preprint](WeightedPermutationScores.pdf) · [LaTeX](WeightedPermutationScores.tex) · [Lean statements](lean/A403329TheoremA.lean) · [Build log](verification.log)

Let $w_0<w_1<\cdots$ be integers. Suppose the consecutive ratios of the positive terms $b_i=w_i-w_0$ are bounded above. For each permutation $\pi$ of $1,\ldots,n$, define

$$D_n(\pi)=\sum_{i=1}^n(\pi(i)-i)w_{n-i}.$$

Only finitely many nonnegative integers are missing from the union of these scores if and only if the successive weight differences have gcd one. In this case, for any fixed natural numbers $p,M$, each sufficiently large target $d$ has more than $M d^p$ representations at every sufficiently large length, with the starting length allowed to depend on $d$.

The [earlier preprint](https://doi.org/10.5281/zenodo.25242313) concerns the particular weights arising from [OEIS A403329](https://oeis.org/A403329). The present paper treats general weights and the complete label set.

## Proof guide

The namespace is `A403329Cofinite`. Subtracting one from both positions and labels gives the zero-based convention in [Core](lean/A403329CofiniteCore.lean). The predicate `Primitive` means that every common natural divisor of the steps is one.

- [Theorem A](lean/A403329TheoremA.lean) gives the criterion and growth result in `score_criterion` and `score_multiplicity`. Their joint formulation `theoremA_bounded` uses only strict increase and a real upper bound on the ratios.
- [Central probabilities](lean/A403329CofiniteNonconcentrated.lean) gives the pointwise estimate and the existence of a coverage threshold. The length at which the estimate starts is existential.
- [Pairing](lean/A403329CofiniteSwapPair.lean) and [grouping](lean/A403329CofiniteSwapArc.lean) prove (11) and (12). [Dispersion](lean/A403329CofiniteDispersed.lean), [covering](lean/A403329CofiniteNonconcentratedMeasure.lean) and [integration](lean/A403329CofiniteNonconcentratedBound.lean) prove (13)–(15).
- [Layer measure](lean/A403329CofiniteLayerSharp.lean) proves (16) with coefficient 64. The [outlier bound](lean/A403329CofiniteOutlierBound.lean) proves (17). The main derivation already works with the [earlier layer constant](lean/A403329CofiniteLayerMeasure.lean).

## Reproduction

Use Python 3.10 or later, Lean 4.19.0 and a Mathlib v4.19.0 checkout with its dependencies and compiled objects. Run `lake exe cache get` from that Mathlib checkout if necessary. Then from this directory run

```sh
python verify.py --lean /path/to/lean-4.19.0/bin/lean --mathlib /path/to/mathlib4
```

Use the actual compiler binary, including the `.exe` suffix on Windows. The verifier takes the local import closure of the entry file, then compiles it sequentially in a new temporary directory. Only external library objects are reused. On Windows the script also waits for free memory and checks for concurrent Lean or rendering work. Use `--resume` with the printed build directory to continue after an interruption. The optional `--aux-lib` accepts a directory of additional Mathlib objects.

The recorded build checked 97 modules and 258 axiom reports. The three digests per module in the log are SHA-256 of source, object and compiler log. Build paths or platforms can affect object and log digests. The two final statements depend only on `propext`, `Classical.choice` and `Quot.sound`. The [paper](WeightedPermutationScores.tex) can be compiled with Tectonic.

## Credits and terms

Under Hudi He's direction, OpenAI Codex developed the arguments, wrote the Lean proofs and drafted the paper. A separate Codex session reviewed the exposition against the formal statements. Copyright © 2026 Hudi He. The paper, LaTeX and explanatory text are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). Original Lean and Python code is distributed under the [MIT License](LICENSE-CODE). The motivating sequence is credited to Stefano Spezia and The OEIS Foundation Inc. in the paper.
