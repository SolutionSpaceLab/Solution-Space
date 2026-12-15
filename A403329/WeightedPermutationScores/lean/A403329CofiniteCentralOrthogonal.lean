import A403329CofiniteCentralPerm

/-! An elementary half-period orthogonality integral. -/
noncomputable section
open MeasureTheory Finset Real
namespace A403329Cofinite

private theorem cos_half_turn : (∫ t in (0:ℝ)..π, cos t) = 0 := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) cos π
  simp only [cos_pi_sub, intervalIntegral.integral_neg, sub_self, sub_zero] at he
  linarith only [he]

private theorem cos_turns (k : ℕ) : (∫ t in (0:ℝ)..((k:ℝ)*π), cos t) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := intervalIntegral.integral_comp_add_right (a := 0) (b := k*π) cos π
    simp only [cos_add_pi, intervalIntegral.integral_neg, zero_add, ih, neg_zero] at he
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (continuous_cos.intervalIntegrable 0 π) (continuous_cos.intervalIntegrable π _),
      cos_half_turn, ← he, add_zero]

private theorem cos_int_turns (k : ℤ) : (∫ t in (0:ℝ)..((k:ℝ)*π), cos t) = 0 := by
  by_cases hk : 0 ≤ k
  · have ht := cos_turns k.toNat
    rwa [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hk] at ht
  have hn : 0 ≤ -k := by omega
  have he := intervalIntegral.integral_comp_neg (a := k*π) (b := 0) cos
  simp only [cos_neg, neg_zero, intervalIntegral.integral_symm 0 (k*π)] at he
  have ht := cos_turns (-k).toNat
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hn, Int.cast_neg, neg_mul] at ht
  linarith only [ht,he]

theorem lattice_orthogonal {L : ℝ} (hL : 0 < L) (a b : ℤ) :
    (∫ z in (0:ℝ)..(L/2), cos ((2*π*((a:ℝ)-b)/L)*z)) =
      (L/2) * (if a = b then (1:ℝ) else 0) := by
  by_cases he : a = b
  · subst a
    simp [intervalIntegral.integral_const]
  have hn : (a:ℝ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
  have hp : 2*π*((a:ℝ)-b)/L ≠ 0 := div_ne_zero
    (mul_ne_zero (by positivity) hn) hL.ne'
  rw [intervalIntegral.integral_comp_mul_left cos hp, mul_zero,
    show 2*π*((a:ℝ)-b)/L*(L/2) = (↑(a-b) : ℝ)*π by push_cast; field_simp; ring,
    cos_int_turns, smul_zero, if_neg he, mul_zero]

#print axioms lattice_orthogonal
end A403329Cofinite