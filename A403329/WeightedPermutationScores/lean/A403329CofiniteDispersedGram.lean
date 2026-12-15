import A403329CofiniteDispersedAverage

/-! Gram factorisation of the joint second moment. -/
noncomputable section
open Finset
open scoped ComplexConjugate
namespace A403329Cofinite
variable {n : ℕ}

private theorem turn_difference (y x : ℝ) :
    turn y * conj (turn x) = turn (y-x) := by
  calc
    _ = (turn (y-x) * turn x) * conj (turn x) := by rw [← turn_add, sub_add_cancel]
    _ = _ := by rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      turn_norm, one_pow, Complex.ofReal_one, mul_one]

private theorem turn_product (t : Finset (Fin n)) (f : Fin n → ℝ) :
    turn (∑ i ∈ t, f i) = ∏ i ∈ t, turn (f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih => rw [sum_insert hi, prod_insert hi, turn_add, ih]

theorem rowPhase_cross (θ : Fin n → ℝ) (a b : Shuffle n) :
    ∑ x, rowPhase θ b x * conj (rowPhase θ a x) =
      ∏ i, turnKernel n (θ (b i) - θ (a i)) := by
  let f (i y : Fin n) := turn ((θ (b i) - θ (a i)) * y.val)
  change _ = ∏ i, ∑ y, f i y
  rw [Fintype.prod_sum (κ := fun _ => Fin n) f]
  refine sum_congr rfl fun x _ => ?_
  rw [rowPhase, rowPhase, turn_difference, ← sum_sub_distrib, turn_product]
  simp only [f, sub_mul]

/-- Each cross term is bounded only after summing over every assignment. -/
theorem symPhase_gram (θ : Fin n → ℝ) (s : Finset (Fin n)) :
    ∑ x, ‖symPhase θ s x‖^2 ≤
      ∑ q : Equiv.Perm s, ∑ r : Equiv.Perm s, ∏ i,
        ‖turnKernel n (θ (Equiv.Perm.ofSubtype r i) - θ (Equiv.Perm.ofSubtype q i))‖ := by
  let f (q r : Equiv.Perm s) (x : Fin n → Fin n) :=
    rowPhase θ (Equiv.Perm.ofSubtype r) x * conj (rowPhase θ (Equiv.Perm.ofSubtype q) x)
  have h (x : Fin n → Fin n) : ‖symPhase θ s x‖^2 = ∑ q, ∑ r, (f q r x).re := by
    simp only [f, symPhase, ← Complex.re_sum, ← sum_mul, ← mul_sum,
      ← map_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [h]
  rw [sum_comm]
  refine sum_le_sum fun q _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun r _ => ?_
  rw [← Complex.re_sum]
  apply (Complex.re_le_norm _).trans
  unfold f
  rw [rowPhase_cross, norm_prod]

#print axioms rowPhase_cross
#print axioms symPhase_gram
end A403329Cofinite
