import A403329CofiniteNonconcentrated
import A403329CofiniteLayerSharp

/-!
# A403329, follow-up B — Theorem A
Hudi He / Solution Space

The main statements below use the standard consecutive labels.
The score in A403329CofiniteCore uses zero-based indexing.
-/
namespace A403329Cofinite
variable {w : Weight}

/-- Every sufficiently large integer occurs if and only if the steps have gcd one.
The bound on the ratios is imposed after translating the first weight to zero. -/
theorem score_criterion (hw : StrictMono w)
    (hb : ∃ M : ℝ, ∀ i : ℕ, 1 ≤ i → b w (i+1) / b w i ≤ M) :
    (∃ F : ℕ, ∀ d : ℕ, F ≤ d → Present w d) ↔
      (∀ g : ℕ, (∀ i : ℕ, 0 < i → (g : ℤ) ∣ (w i - w (i-1))) → g = 1) :=
  (theoremA_bounded hw hb).1

/-- For a fixed large target d, the same d has more than M*d^p
representations at every sufficiently large length n. -/
theorem score_multiplicity (hw : StrictMono w) (hb : BoundedRatios w) (hp : Primitive w) :
    ∀ p M : ℕ, ∃ F : ℕ, ∀ d : ℕ, F ≤ d →
      ∃ k : ℕ, ∀ n : ℕ, k ≤ n → M*d^p < mass w n d :=
  (theoremA_bounded hw hb).2 hp

#check phi_formula13
#check formula14
#check formula15
#check formula16_manuscript
#check formula16_strong
#check primitive_formula17
#check count_and_cover_of_primitive
#check theoremA_bounded
#print axioms score_criterion
#print axioms score_multiplicity
end A403329Cofinite
