import A403329CofiniteSwapCross

/-! One outer position swapped with each of h inner positions. No identity term. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

variable {θ : Fin n → ℝ} {s H t : Finset (Fin n)} {i : Fin n} {h : ℕ}
  {f : Shuffle n → ℂ}

private theorem row_cross (hh : 0 < h) (hc : H.card = h)
    (hi : i ∉ H) (hit : i ∉ t) (hHt : Disjoint H t)
    (hs : 16*h*(n-t.card) ≤ n) (hf : FreeOn s f) (hH : H ⊆ s) (ht : t ⊆ s)
    {j : Fin n} (hj : j ∈ H) (hx : 32*(h:ℝ) ≤ n*arcDist (θ i-θ j)) :
    ∑ p, ‖f p‖^2 * (∑ k ∈ H, swapCross θ i j k p) ≤ 2*energy f := by
  have hb (k : Fin n) (hk : k ∈ H.erase j) :
      ∑ p, ‖f p‖^2 * swapCross θ i j k p ≤ energy f * (1/(h:ℝ)) := by
    obtain ⟨hkj,hk⟩ := mem_erase.mp hk
    have h₁ : 16*h*(n-(insert j t).card) ≤ n :=
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
        (card_le_card (subset_insert j t)) n)).trans hs
    exact cross_weighted hh h₁ (by simp [ne_of_mem_of_not_mem hj hi |>.symm,hit])
      (mem_insert_self _ _) (by simp [hkj,disjoint_left.mp hHt hk]) hx
      (hf.subset (insert_subset (hH hj) ht))
  simp_rw [mul_sum]
  rw [sum_comm,← sum_erase_add _ _ hj]
  simp only [cross_diag, mul_one,two_mul]
  apply add_le_add _ le_rfl
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul]
  have hle : (↑(H.erase j).card:ℝ) ≤ h := by
    exact_mod_cast (card_le_card (erase_subset j H)).trans_eq hc
  apply (mul_le_mul_of_nonneg_right hle
    (mul_nonneg (energy_nn f) (by positivity : (0:ℝ) ≤ 1/h))).trans_eq
  have : (0:ℝ) < h := by positivity
  field_simp

theorem block_energy (hh : 0 < h) (hc : H.card = h)
    (hi : i ∉ H) (hit : i ∉ t) (hHt : Disjoint H t)
    (hs : 16*h*(n-t.card) ≤ n) (hf : FreeOn s f) (hH : H ⊆ s) (ht : t ⊆ s)
    (hx : ∀ j ∈ H, 32*(h:ℝ) ≤ n*arcDist (θ i-θ j)) :
    energy (fun p => f p * ∑ j ∈ H, swapPhase θ i j p) ≤
      (h:ℝ)^2*energy f*(2/h) := by
  have he := sum_le_sum (s := H) (fun j hj =>
    row_cross hh hc hi hit hHt hs hf hH ht hj (hx j hj))
  unfold energy
  simp only [norm_mul,mul_pow,cross_sum]
  conv => lhs; arg 2; ext p; rw [mul_sum]
  rw [sum_comm]
  apply he.trans_eq
  rw [sum_const,hc,nsmul_eq_mul,energy]
  have : (0:ℝ) < h := by positivity
  field_simp
  ring

theorem damp_block (hh : 0 < h) (hc : H.card = h)
    (hi : i ∉ H) (hit : i ∉ t) (hHt : Disjoint H t)
    (hs : 16*h*(n-t.card) ≤ n) (his : i ∈ s) (hH : H ⊆ s) (ht : t ⊆ s)
    (hx : ∀ j ∈ H, 32*(h:ℝ) ≤ n*arcDist (θ i-θ j))
    {D : ℝ} (hd : 0 ≤ D) (hrec : Damps θ t D) :
    Damps θ s (2/h * D) := by
  apply hrec.step hd (by positivity : (0:ℝ) < h)
  intro f hf
  refine ⟨fun p => f p * ∑ j ∈ H, swapPhase θ i j p,?_,?_,
    block_energy hh hc hi hit hHt hs hf hH ht hx⟩
  · intro a ha b hb p
    simp only [hf a (ht ha) b (ht hb)]
    congr 1
    exact sum_congr rfl fun j hj =>
      swapPhase_fixed (ne_of_mem_of_not_mem ha hit).symm (ne_of_mem_of_not_mem hb hit).symm
        (ne_of_mem_of_not_mem ha (disjoint_left.mp hHt hj)).symm
        (ne_of_mem_of_not_mem hb (disjoint_left.mp hHt hj)).symm _
  rw [signal_sum]
  have e := sum_congr (s₁ := H) rfl (fun j hj => signal_swap hf his (hH hj) θ)
  rw [e,sum_const,nsmul_eq_mul,hc,Complex.ofReal_natCast]

#print axioms block_energy
#print axioms damp_block
end A403329Cofinite
