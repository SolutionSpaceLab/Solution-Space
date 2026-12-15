import A403329CofiniteDispersedRow

/-! Symmetrise the phase rows on s, then allow all label assignments in the second moment. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ}

/-- The same injection works for the full label assignments and the residual permutations. -/
theorem sum_perm_le_functions {α : Type} [Fintype α] [DecidableEq α]
    (f : (α → α) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ p : Equiv.Perm α, f p ≤ ∑ x, f x := by
  let e : Equiv.Perm α → (α → α) := fun p => p
  have he : Function.Injective e := Equiv.coe_fn_injective
  change ∑ p, f (e p) ≤ _
  rw [← sum_image he.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hf x

def rowPhase (θ : Fin n → ℝ) (a : Shuffle n) (x : Fin n → Fin n) : ℂ :=
  turn (∑ i, θ (a i) * (x i).val)

def symPhase (θ : Fin n → ℝ) (s : Finset (Fin n)) (x : Fin n → Fin n) : ℂ :=
  ∑ q : Equiv.Perm s, rowPhase θ (Equiv.Perm.ofSubtype q) x

theorem rowPhase_perm (θ : Fin n → ℝ) (a p : Shuffle n) :
    rowPhase θ a p = carrier θ (p * a⁻¹) := by
  unfold rowPhase carrier
  congr 1
  conv => rhs; rw [← Equiv.sum_comp a]
  simp [Equiv.Perm.mul_apply]

theorem symPhase_sum (θ : Fin n → ℝ) (s : Finset (Fin n)) :
    ∑ p : Shuffle n, symPhase θ s p =
      (s.card.factorial : ℂ) * ∑ p, carrier θ p := by
  have h (a : Shuffle n) : ∑ p : Shuffle n, rowPhase θ a p = ∑ p, carrier θ p := by
    simp_rw [rowPhase_perm]
    exact Equiv.sum_comp (Equiv.mulRight a⁻¹) (carrier θ)
  unfold symPhase
  rw [sum_comm]
  simp_rw [h]
  simp [Fintype.card_perm, nsmul_eq_mul]

theorem symPhase_cauchy (θ : Fin n → ℝ) (s : Finset (Fin n)) :
    ((s.card.factorial : ℝ) * ‖∑ p, carrier θ p‖)^2 ≤
      n.factorial * ∑ x, ‖symPhase θ s x‖^2 := by
  have he := congrArg norm (symPhase_sum θ s)
  rw [norm_mul, Complex.norm_natCast] at he
  rw [← he]
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le univ (fun p : Shuffle n => symPhase θ s p)) 2).trans
  have h : (∑ p : Shuffle n, ‖symPhase θ s p‖)^2 ≤
      (n.factorial : ℝ) * ∑ p : Shuffle n, ‖symPhase θ s p‖^2 := by
    simpa [Shuffle, Fintype.card_perm] using sum_mul_sq_le_sq_mul_sq univ
      (fun _ : Shuffle n => (1:ℝ)) (fun p => ‖symPhase θ s p‖)
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_perm_le_functions (fun x => ‖symPhase θ s x‖^2) (fun _ => sq_nonneg _))
    (Nat.cast_nonneg _))

#print axioms sum_perm_le_functions
#print axioms rowPhase_perm
#print axioms symPhase_sum
#print axioms symPhase_cauchy
end A403329Cofinite
