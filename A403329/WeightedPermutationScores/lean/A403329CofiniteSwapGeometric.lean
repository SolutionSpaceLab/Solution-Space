import A403329CofiniteSwapPair

/-! Geometric cancellation after removing an arbitrary small set of labels. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

theorem turn_nat (x : ℝ) (a : ℕ) : turn (x*a) = turn x ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.cast_succ,mul_add,mul_one,turn_add,ih,pow_succ]

theorem chord_circle (x : ℝ) : 4*arcDist x ≤ ‖turn x - 1‖ := by
  simpa only [turn_period,arcDist] using turn_chord (abs_sub_round x)

theorem turn_geometric (x : ℝ) (n : ℕ) :
    4*arcDist x * ‖∑ a ∈ range n, turn (x*a)‖ ≤ 2 := by
  apply (mul_le_mul_of_nonneg_right (chord_circle x) (norm_nonneg _)).trans
  simp_rw [turn_nat]
  rw [← norm_mul,mul_geom_sum]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,turn_norm,one_pow,norm_one]
  norm_num

variable {h : ℕ} {x : ℝ}

/-- The omitted labels can depend arbitrarily on the frozen permutation. -/
theorem residual_geometric (hh : 0 < h)
    (A : Finset ℕ) (ha : A ⊆ range n) (hc : 16*h*(n-A.card) ≤ n)
    (hx : 32*(h:ℝ) ≤ n*arcDist x) :
    ‖∑ y ∈ A, turn (x*y)‖ ≤ A.card * (1/(h:ℝ)) := by
  let g (y : ℕ) := turn (x*y)
  have h₀ : A.card ≤ n := (card_le_card ha).trans_eq (card_range _)
  have hd : 16*(n-A.card) ≤ n := by
    have := Nat.mul_le_mul_right (n-A.card) (show 16 ≤ 16*h by omega)
    omega
  have hd' : 16*(h:ℝ)*(n-A.card) ≤ n := by
    rw [← Nat.cast_sub h₀]
    exact_mod_cast hc
  have he : (n:ℝ) ≤ 2*A.card := by exact_mod_cast (show n ≤ 2*A.card by omega)
  have ht : ‖∑ y ∈ range n \ A, g y‖ ≤ (n:ℝ)-A.card := by
    apply (norm_sum_le _ _).trans
    simp only [g,turn_norm,sum_const,nsmul_eq_mul,mul_one,card_sdiff ha,card_range,
      Nat.cast_sub h₀]
    exact le_rfl
  have hu : ‖∑ y ∈ A, g y‖ ≤ ‖∑ y ∈ range n, g y‖ + ((n:ℝ)-A.card) := by
    apply le_trans _ (add_le_add le_rfl ht)
    have e := norm_sub_le (∑ y ∈ range n, g y) (∑ y ∈ range n \ A, g y)
    rwa [show (∑ y ∈ range n, g y) - ∑ y ∈ range n \ A, g y = ∑ y ∈ A, g y from
      sub_eq_iff_eq_add.mpr (by rw [add_comm,sum_sdiff ha])] at e
  have hg : 64*(h:ℝ)*‖∑ y ∈ range n, g y‖ ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right hx (norm_nonneg (∑ y ∈ range n, g y))
    have h₂ := mul_le_mul_of_nonneg_left (turn_geometric x n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    unfold g at *
    linarith only [h₁,h₂]
  change ‖∑ y ∈ A, g y‖ ≤ _
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hg,he,hd',mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h : (0:ℝ) ≤ h),
    Nat.cast_nonneg n (α := ℝ)]

#print axioms turn_geometric
#print axioms residual_geometric
end A403329Cofinite
