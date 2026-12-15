import A403329CofiniteSwapAverage
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A change of variables on permutations and a bound for the number of
exceptional partners when we move each label in turn to a fixed position. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ}

/-- Move the label e(p(i)) to i, exchanging it with the current label. -/
def labelMove (i : Fin n) (e p : Shuffle n) : Shuffle n :=
  p * Equiv.swap i (p.symm (e (p i)))

theorem labelMove_inverse (i : Fin n) (e p : Shuffle n) :
    labelMove i e.symm (labelMove i e p) = p := by
  have h₁ : labelMove i e p i = e (p i) := by
    rw [labelMove, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]
  have h₂ : (labelMove i e p).symm (p i) = p.symm (e (p i)) := by
    apply (labelMove i e p).symm_apply_eq.mpr
    rw [labelMove, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  rw [labelMove, h₁, Equiv.symm_apply_apply, h₂, labelMove, Equiv.mul_swap_mul_self]

def labelReindex (i : Fin n) (e : Shuffle n) : Equiv.Perm (Shuffle n) where
  toFun := labelMove i e
  invFun := labelMove i e.symm
  left_inv := labelMove_inverse i e
  right_inv := labelMove_inverse i e.symm

theorem successor_val (y : Fin n) (hy : (finRotate n y).val ≠ 0) :
    (finRotate n y).val = y.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 y
  | succ k =>
    apply coe_finRotate_of_ne_last
    intro h
    rw [h, finRotate_last] at hy
    exact hy rfl

/-- For r ranging over all positions, q(r) is the position of the cyclic
successor of p(r) in the original permutation. If q(r) avoids the exceptional
set, i, and the location of zero, it remains the partner after swapping i,r. -/
private theorem relocation_bound (i : Fin n) (bad : Finset (Fin n)) (g : Shuffle n → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (h₂ : ∀ p, g p ≤ 2)
    (hgood : ∀ (p : Shuffle n) (j : Fin n), p j = finRotate n (p i) →
      (p j).val = (p i).val + 1 → j ∉ bad → g p ≤ d) (p : Shuffle n) :
    ∑ r, g (p * Equiv.swap i r) ≤ (n:ℝ)*d + ((bad.card:ℝ)+2)*2 := by
  let zero : Fin n := ⟨0, (Nat.zero_le i.val).trans_lt i.isLt⟩
  let q : Shuffle n := (p.trans (finRotate n)).trans p.symm
  let s := insert i (insert (p.symm zero) bad)
  have hc : s.card ≤ bad.card + 2 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)
  let f (j : Fin n) := if j ∈ s then (2:ℝ) else 0
  have h (r : Fin n) : g (p * Equiv.swap i r) ≤ d + f (q r) := by
    by_cases he : q r ∈ s
    · rw [show f (q r) = 2 from if_pos he]
      exact (h₂ _).trans (le_add_of_nonneg_left hd)
    rw [show f (q r) = 0 from if_neg he, add_zero]
    simp only [s, mem_insert, not_or] at he
    have hq : p (q r) = finRotate n (p r) := p.apply_symm_apply _
    have hnz : (finRotate n (p r)).val ≠ 0 := by
      intro hz
      apply he.2.1
      exact congrArg p.symm (show finRotate n (p r) = zero from Fin.ext hz)
    have hv := successor_val (p r) hnz
    have hne : q r ≠ r := by
      intro eq
      rw [← hq, eq] at hv
      omega
    have hi : (p * Equiv.swap i r) i = p r := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have hj : (p * Equiv.swap i r) (q r) = finRotate n (p r) := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne he.1 hne, hq]
    exact hgood _ (q r) (by rw [hi, hj]) (by rw [hi, hj, hv]) he.2.2
  calc
    _ ≤ ∑ r, (d + f (q r)) := sum_le_sum fun r _ => h r
    _ = (n:ℝ)*d + (s.card:ℝ)*2 := by
      rw [sum_add_distrib, Equiv.sum_comp q f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp [f, sum_ite, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact_mod_cast hc

/-- Double counting over the right translations p ↦ p * swap i r. -/
theorem step_average (i : Fin n) (bad : Finset (Fin n)) (g : Shuffle n → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (h₂ : ∀ p, g p ≤ 2)
    (hgood : ∀ (p : Shuffle n) (j : Fin n), p j = finRotate n (p i) →
      (p j).val = (p i).val + 1 → j ∉ bad → g p ≤ d) :
    (n:ℝ) * ∑ p, g p ≤ n.factorial * ((n:ℝ)*d + ((bad.card:ℝ)+2)*2) := by
  have hr (r : Fin n) : ∑ p, g p = ∑ p, g (p * Equiv.swap i r) :=
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i r)) g).symm
  calc
    _ = ∑ _ : Fin n, ∑ p, g p := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ r, ∑ p, g (p * Equiv.swap i r) := sum_congr rfl fun r _ => hr r
    _ = ∑ p, ∑ r, g (p * Equiv.swap i r) := sum_comm
    _ ≤ ∑ _ : Shuffle n, ((n:ℝ)*d + ((bad.card:ℝ)+2)*2) :=
      sum_le_sum fun p _ => relocation_bound i bad g hd h₂ hgood p
    _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

#print axioms labelMove_inverse
#print axioms successor_val
#print axioms step_average
end A403329Cofinite
