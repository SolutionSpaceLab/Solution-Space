import A403329CofiniteDispersedCover

/-! Absolute row sums of the unnormalised Gram matrix. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ} {τ W x : ℝ} {θ : Fin n → ℝ} {s : Finset (Fin n)}

def turnKernel (n : ℕ) (x : ℝ) : ℂ := ∑ y : Fin n, turn (x*y.val)

theorem turnKernel_le (n : ℕ) (x : ℝ) : ‖turnKernel n x‖ ≤ n := by
  unfold turnKernel
  apply (norm_sum_le _ _).trans
  simp

theorem turnKernel_far (hn : 0 < n) (hτ : 0 < τ) (hW : 1/τ ≤ W)
    (hx : W/n ≤ arcDist x) : ‖turnKernel n x‖ ≤ τ*n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : 1 ≤ arcDist x * n * τ :=
    (div_le_iff₀ hτ).mp (hW.trans ((div_le_iff₀ hn').mp hx))
  have h₂ : 4*arcDist x * ‖turnKernel n x‖ ≤ 2 := by
    rw [turnKernel, Fin.sum_univ_eq_sum_range (fun a => turn (x*a)) n]
    exact turn_geometric x n
  have hd : 0 < arcDist x := (div_pos ((div_pos zero_lt_one hτ).trans_le hW) hn').trans_le hx
  apply le_of_mul_le_mul_left _ hd
  linarith only [h₁, h₂]

/-- Count the entire near arc, including repeated phases and the diagonal. -/
theorem sparse_row (hn : 0 < n) (hτ : 0 < τ) (hW : 1/τ ≤ W)
    (hs : ∀ c : ℝ, ((s ∩ arcSet θ c (W/n)).card : ℝ) ≤ τ*n) (i : Fin n) :
    ∑ j ∈ s, ‖turnKernel n (θ j - θ i)‖ ≤ 2*τ*(n:ℝ)^2 := by
  let d := s ∩ arcSet θ (θ i) (W/n)
  have hd : d ⊆ s := inter_subset_left
  have hnear : ∑ j ∈ d, ‖turnKernel n (θ j - θ i)‖ ≤ τ*n*n := by
    apply (sum_le_sum (fun j _ => turnKernel_le n (θ j - θ i))).trans
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hs (θ i)) (Nat.cast_nonneg _)
  have hfar : ∑ j ∈ s \ d, ‖turnKernel n (θ j - θ i)‖ ≤ n*(τ*n) := by
    have he (j : Fin n) (hj : j ∈ s \ d) : ‖turnKernel n (θ j - θ i)‖ ≤ τ*n := by
      obtain ⟨hjs, hjd⟩ := mem_sdiff.mp hj
      apply turnKernel_far hn hτ hW
      exact le_of_not_ge fun h => hjd (mem_inter.mpr ⟨hjs, arc_mem.mpr h⟩)
    apply (sum_le_sum he).trans
    rw [sum_const, nsmul_eq_mul]
    have hcard := card_le_card (subset_univ (s \ d))
    rw [card_univ, Fintype.card_fin] at hcard
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
  rw [← sum_sdiff hd]
  exact (add_le_add hfar hnear).trans_eq (by ring)

#print axioms turnKernel_le
#print axioms turnKernel_far
#print axioms sparse_row
end A403329Cofinite
