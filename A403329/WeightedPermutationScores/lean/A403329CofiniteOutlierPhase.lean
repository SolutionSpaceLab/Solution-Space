import A403329CofiniteOutlierStep
import A403329CofiniteSwapArc

/-! First-order cancellation from one separated phase. All sums here are
over the full permutation group with the standard consecutive labels. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ} {W η : ℝ}

private theorem turn_upper (t : ℝ) : ‖turn t - 1‖ ≤ 16 * |t| := by
  have h : ‖(↑(2*π*t) : ℂ) * Complex.I‖ ≤ 8*|t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_le_four]) (abs_nonneg _)
  by_cases ht : 8*|t| ≤ 1
  · unfold turn
    exact (Complex.norm_exp_sub_one_le (h.trans ht)).trans (by linarith only [h])
  apply (norm_sub_le _ _).trans
  rw [turn_norm, norm_one]
  linarith only [ht]

theorem chord_circle_upper (x : ℝ) : ‖turn x - 1‖ ≤ 16 * arcDist x := by
  have h := turn_upper (x - round x)
  rw [turn_period] at h
  exact h

def stepError (θ : Fin n → ℝ) (i : Fin n) (ξ : ℝ) (p : Shuffle n) : ℝ :=
  ‖carrier θ p * turn (θ i - ξ) - carrier θ (labelMove i (finRotate n) p)‖

private theorem error_adjacent (θ : Fin n → ℝ) (i j : Fin n) (ξ : ℝ) (p : Shuffle n)
    (hj : p j = finRotate n (p i)) (hv : (p j).val = (p i).val + 1) :
    stepError θ i ξ p = ‖turn (θ j - ξ) - 1‖ := by
  have e : turn (θ i - ξ) - turn (θ i - θ j) =
      turn (θ i - θ j) * (turn (θ j - ξ) - 1) := by
    rw [mul_sub, mul_one, ← turn_add, sub_add_sub_cancel]
  rw [stepError, labelMove, ← hj, Equiv.symm_apply_apply, carrier_swap, ← mul_sub,
    norm_mul, carrier, turn_norm, one_mul, swapPhase, hv, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left, mul_one, e, norm_mul, turn_norm, one_mul]

theorem advance_error_sum (θ : Fin n → ℝ) (i : Fin n) (ξ : ℝ) (hW : 0 ≤ W) :
    (n:ℝ) * ∑ p, stepError θ i ξ p ≤
      n.factorial * (16*W + ((misses θ ξ (W/n):ℝ)+2)*2) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have h₂ (p : Shuffle n) : stepError θ i ξ p ≤ 2 := by
    unfold stepError
    apply (norm_sub_le _ _).trans
    rw [norm_mul, carrier, carrier, turn_norm, turn_norm, turn_norm]
    norm_num
  have hgood (p : Shuffle n) (j : Fin n) (hj : p j = finRotate n (p i))
      (hv : (p j).val = (p i).val + 1) (hb : j ∉ univ \ arcSet θ ξ (W/n)) :
      stepError θ i ξ p ≤ 16*(W/n) := by
    have ha : j ∈ arcSet θ ξ (W/n) := by simpa using hb
    rw [error_adjacent θ i j ξ p hj hv]
    exact (chord_circle_upper _).trans (mul_le_mul_of_nonneg_left (arc_mem.mp ha) (by norm_num))
  have h := step_average i (univ \ arcSet θ ξ (W/n)) (stepError θ i ξ)
    (by positivity : 0 ≤ 16*(W/n)) h₂ hgood
  rw [misses_card, show (n:ℝ)*(16*(W/n)) = 16*W by field_simp] at h
  exact h

/-- The two carrier sums coincide under the bijective change of labels.
The difference therefore controls the original sum times a fixed chord. -/
theorem carrier_outlier (θ : Fin n → ℝ) (i : Fin n) (ξ : ℝ) (hW : 0 ≤ W)
    (hi : η ≤ arcDist (θ i - ξ)) :
    (n:ℝ) * (‖∑ p, carrier θ p‖ * (4*η)) ≤
      n.factorial * (16*W + ((misses θ ξ (W/n):ℝ)+2)*2) := by
  have he : ∑ p, carrier θ (labelMove i (finRotate n) p) = ∑ p, carrier θ p :=
    Equiv.sum_comp (labelReindex i (finRotate n)) (carrier θ)
  have hc : 4*η ≤ ‖turn (θ i - ξ) - 1‖ :=
    (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)).trans (chord_circle _)
  apply le_trans _ (advance_error_sum θ i ξ hW)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans
  rw [← norm_mul, mul_sub, mul_one]
  have h := norm_sum_le univ (fun p : Shuffle n =>
    carrier θ p * turn (θ i - ξ) - carrier θ (labelMove i (finRotate n) p))
  rw [sum_sub_distrib, ← sum_mul, he] at h
  exact h

#print axioms chord_circle_upper
#print axioms advance_error_sum
#print axioms carrier_outlier
end A403329Cofinite
