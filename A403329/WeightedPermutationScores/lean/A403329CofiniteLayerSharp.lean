import A403329CofiniteLayer
import A403329CofiniteLayerSharpZero
import A403329CofiniteLayerSharpMeasure
import A403329CofiniteLayerSharpPower

/-! Formula (16) on the full signed period for the original phases.
The three bounds below use the same set as the previous theorem formula16. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
open SharpLayer

variable {w : Weight} {n m R : ℕ} {K W : ℝ}

/-- The estimates in the three cases give 64 and the threshold R^25. -/
theorem formula16_strong (hw : StrictMono w) (hr : Ratio w R) (hK : (R:ℝ)^25 ≤ K)
    (hW : 1 ≤ W) (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hm : 2*m+2 ≤ n) :
    volume {u : ℝ | |u| ≤ 1/2 ∧ ∃ ξ, misses (angles w n u) ξ (W/n) ≤ m} ≤
      ENNReal.ofReal (64*b w 1*(W/n)*K^m/B w n) := by
  have hn₂ : 2 ≤ n := by omega
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn₂)
  have ha := b_nonneg hw 1
  have hδ := div_nonneg (zero_le_one.trans hW) (Nat.cast_nonneg n)
  by_cases hm₀ : m = 0
  · subst m
    rw [pow_zero,mul_one]
    exact zero_measure hw hr hW hn hn' hn₂
  rcases le_total (B w n) (2*b w 1*(R:ℝ)^(4*m)) with hs|hl
  · exact (pair_measure hw hm hδ).trans
      (ENNReal.ofReal_le_ofReal (short_cost hr.1 hK (by omega) ha hB hδ hs))
  exact (long_measure hw hr hW hn hn' hm hl).trans
    (ENNReal.ofReal_le_ofReal (long_cost hr.1 hK (by omega) ha hB hδ))

/-- Formula (16) with the exact prefactor and any K ≥ R^40. -/
theorem formula16_sharp (hw : StrictMono w) (hr : Ratio w R) (hK : (R:ℝ)^40 ≤ K)
    (hW : 1 ≤ W) (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hm : 2*m+2 ≤ n) :
    volume {u : ℝ | |u| ≤ 1/2 ∧ ∃ ξ, misses (angles w n u) ξ (W/n) ≤ m} ≤
      ENNReal.ofReal (100*b w 1*W*K^m/(n*B w n)) := by
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := hr.1; omega)
  have hk : (R:ℝ)^25 ≤ K := (pow_le_pow_right₀ hR (by decide : 25 ≤ 40)).trans hK
  have hk₀ : 0 ≤ K := (by positivity : 0 ≤ (R:ℝ)^25).trans hk
  have h₀ : 0 ≤ W := zero_le_one.trans hW
  have hB : 0 ≤ B w n := b_nonneg hw _
  have ha := b_nonneg hw 1
  apply (formula16_strong hw hr hk hW hn hn' hm).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 64*(b w 1*W*K^m)/(n*B w n) := by rw [← mul_div_assoc,div_mul_eq_mul_div,div_div]; ring
    _ ≤ 100*(b w 1*W*K^m)/(n*B w n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (by positivity)
    _ = _ := by ring

/-- Manuscript choice P = 4R², K = P^128. -/
theorem formula16_manuscript (hw : StrictMono w) (hr : Ratio w R)
    (hW : 1 ≤ W) (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hm : 2*m+2 ≤ n) :
    volume {u : ℝ | |u| ≤ 1/2 ∧ ∃ ξ, misses (angles w n u) ξ (W/n) ≤ m} ≤
      ENNReal.ofReal (100*b w 1*W*((4*(R:ℝ)^2)^128)^m/(n*B w n)) := by
  refine formula16_sharp hw hr ?_ hW hn hn' hm
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by have := hr.1; omega)
  calc
    _ ≤ (R:ℝ)^(2*128) := pow_le_pow_right₀ hR (by decide)
    _ = ((R:ℝ)^2)^128 := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg (R:ℝ)]) _

#print axioms formula16_strong
#print axioms formula16_sharp
#print axioms formula16_manuscript
end A403329Cofinite
