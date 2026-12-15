import A403329CofiniteSwapGeometric

/-! Cross terms between two star transpositions, with all earlier weights retained. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

open scoped ComplexConjugate
variable {s : Finset (Fin n)} {θ : Fin n → ℝ} {i j k : Fin n} {h : ℕ}

def swapCross (θ : Fin n → ℝ) (i j k : Fin n) (p : Shuffle n) : ℝ :=
  (swapPhase θ i j p * conj (swapPhase θ i k p)).re

@[simp] theorem cross_diag (θ : Fin n → ℝ) (i j : Fin n) (p : Shuffle n) :
    swapCross θ i j j p = 1 := by
  rw [swapCross,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,swapPhase,
    turn_norm,one_pow]

theorem cross_sum (θ : Fin n → ℝ) (i : Fin n) (H : Finset (Fin n)) (p : Shuffle n) :
    ‖∑ j ∈ H, swapPhase θ i j p‖^2 = ∑ j ∈ H, ∑ k ∈ H, swapCross θ i j k p := by
  simp only [swapCross,← Complex.re_sum,← mul_sum,← sum_mul,← map_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem cross_pool (hh : 0 < h) (hs : 16*h*(n-s.card) ≤ n)
    (hi : i ∉ s) (hj : j ∈ s) (hk : k ∉ s)
    (hx : 32*(h:ℝ) ≤ n*arcDist (θ i-θ j)) (p : Shuffle n) :
    ∑ r ∈ s, swapCross θ i j k (p * Equiv.swap j r) ≤ s.card*(1/(h:ℝ)) := by
  let x := θ i-θ j
  let z := turn (-(x*(p i).val)) * conj (swapPhase θ i k p)
  have hz : ‖z‖ = 1 := by simp [z,swapPhase]
  have e (r : Fin n) (hr : r ∈ s) :
      swapCross θ i j k (p * Equiv.swap j r) = (turn (x*(p r).val)*z).re := by
    have hij : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
    have hir : i ≠ r := ne_of_mem_of_not_mem hr hi |>.symm
    rw [swapCross,swapPhase_fixed hij hir (ne_of_mem_of_not_mem hj hk).symm
      (ne_of_mem_of_not_mem hr hk).symm]
    unfold z
    rw [← mul_assoc,← turn_add,swapPhase,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hij hir,mul_sub,sub_eq_add_neg]
  have hg := residual_geometric hh _ (labels_sub s p) (by rw [labels_card]; exact hs) hx
  rw [labels_sum,labels_card] at hg
  rw [sum_congr rfl e,← Complex.re_sum,← sum_mul]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,hz,mul_one]
  exact hg

theorem cross_weighted (hh : 0 < h) (hs : 16*h*(n-s.card) ≤ n)
    (hi : i ∉ s) (hj : j ∈ s) (hk : k ∉ s)
    (hx : 32*(h:ℝ) ≤ n*arcDist (θ i-θ j)) {f : Shuffle n → ℂ} (hf : FreeOn s f) :
    ∑ p, ‖f p‖^2 * swapCross θ i j k p ≤ energy f * (1/(h:ℝ)) :=
  transfer_swap hf hj _ (cross_pool hh hs hi hj hk hx)

#print axioms cross_sum
#print axioms cross_weighted
end A403329Cofinite
