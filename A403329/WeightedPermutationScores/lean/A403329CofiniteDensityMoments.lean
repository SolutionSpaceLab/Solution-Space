import A403329CofiniteDensityFubini

noncomputable section
open MeasureTheory Finset
namespace A403329Cofinite.Density

/-- Conditional moments of one signed, scaled uniform coordinate. -/
theorem uniform_sq (y a : ℝ) :
    (∫ u, (y+a*u)^2 ∂uniform) = y^2 + a^2/12 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [uniform_interval, intervalIntegral.integral_comp_add_mul (fun t => t^2) ha,
    smul_eq_mul, power_integral]
  norm_num
  field_simp
  ring

theorem uniform_four (y a : ℝ) :
    (∫ u, (y+a*u)^4 ∂uniform) = y^4 + a^2/2*y^2 + a^4/80 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [uniform_interval, intervalIntegral.integral_comp_add_mul (fun t => t^4) ha,
    smul_eq_mul, power_integral]
  norm_num
  field_simp
  ring

/-- A partial sum of the first k+1 terms. Its first coefficient must be nonzero. -/
def series (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => box (a 0)
  | k+1 => step (series a k) (a (k+1))

theorem series_shape (a : ℕ → ℝ) (k : ℕ) : Shape (series a k) := by
  induction k with
  | zero => exact box_shape _
  | succ k ih => exact ih.step _

theorem series_continuous {a : ℕ → ℝ} {k : ℕ} (ha : a (k+1) ≠ 0) :
    Continuous (series a (k+1)) :=
  step_continuous (series_shape a k).int ha

/-- The squared and fourth-power sums are kept separate to give the exact correction. -/
structure Moments (f : ℝ → ℝ) (S Q : ℝ) : Prop where
  mass : (∫ t, f t) = 1
  second : (∫ t, t^2 * f t) = S/12
  fourth : (∫ t, t^4 * f t) = S^2/48 - Q/120

theorem box_moments {a : ℝ} (ha : a ≠ 0) : Moments (box a) (a^2) (a^4) := by
  constructor
  · simpa using box_test ha (fun _ => 1)
  · rw [box_test ha (fun t => t^2)]
    simpa using uniform_sq 0 a
  · rw [box_test ha (fun t => t^4)]
    have h := uniform_four 0 a
    simp only [zero_add, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero] at h
    rw [h]
    ring

theorem Moments.step {f : ℝ → ℝ} {S Q : ℝ} (hm : Moments f S Q) (hf : Shape f)
    (a : ℝ) : Moments (Density.step f a) (S+a^2) (Q+a^4) := by
  constructor
  · simpa [hm.mass] using step_cont_test hf (g := fun _ => 1) continuous_const a
  · rw [step_cont_test hf (g := fun t => t^2) (by fun_prop)]
    simp_rw [uniform_sq, add_mul]
    rw [integral_add (hf.int_pow 2) (hf.int.const_mul _), integral_const_mul,
      hm.second, hm.mass]
    ring
  · rw [step_cont_test hf (g := fun t => t^4) (by fun_prop)]
    simp_rw [uniform_four, add_mul, mul_assoc (a^2/2)]
    rw [integral_add ((hf.int_pow 4).add'' ((hf.int_pow 2).const_mul _)) (hf.int.const_mul _),
      integral_add (hf.int_pow 4) ((hf.int_pow 2).const_mul _), integral_const_mul,
      integral_const_mul, hm.fourth, hm.second, hm.mass]
    ring

theorem series_moments {a : ℕ → ℝ} (ha : a 0 ≠ 0) (k : ℕ) :
    Moments (series a k) (∑ i ∈ range (k+1), a i ^ 2) (∑ i ∈ range (k+1), a i ^ 4) := by
  induction k with
  | zero => simpa [series] using box_moments ha
  | succ k ih =>
    rw [sum_range_succ _ (k+1), sum_range_succ (fun i => a i ^ 4) (k+1)]
    exact ih.step (series_shape a k) _

end A403329Cofinite.Density
