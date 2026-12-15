import A403329CofiniteGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! A moment bound without any representation as a mixture. -/
noncomputable section
open MeasureTheory Set
namespace A403329Cofinite.Density

def Radial (f : ℝ → ℝ) : Prop := ∀ ⦃x y : ℝ⦄, |x| ≤ |y| → f y ≤ f x

/-- The particular antiderivative needed for both the cutoff and the uniform moments. -/
theorem power_integral (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, x ^ n) = (b^(n+1) - a^(n+1)) / (↑n + 1 : ℝ) := by
  rw [sub_div]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x ^ (n+1) / (↑n + 1 : ℝ)) ?_ (Continuous.intervalIntegrable
      (by fun_prop) a b)
  intro x _
  have h := (hasDerivAt_pow (𝕜 := ℝ) (n+1) x).div_const ((n:ℝ)+1)
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)] at h
  exact h

private def cut (u r : ℝ) : ℝ → ℝ :=
  (Icc (-u) u).indicator fun t => 3*t^2-r^2

private theorem cut_int (u r : ℝ) : Integrable (cut u r) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (Continuous.integrableOn_Icc (by fun_prop))

private theorem cut_eval {u : ℝ} (hu : 0 ≤ u) (r : ℝ) :
    (∫ t, cut u r t) = 2*u^3 - 2*u*r^2 := by
  unfold cut
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hu), intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, power_integral, intervalIntegral.integral_const,
    smul_eq_mul]
  norm_num
  ring

private theorem center_part {f : ℝ → ℝ} (hm : Radial f) (t r : ℝ) :
    (3*t^2-r^2) * f t ≤ (3*t^2-r^2) * f (Real.sqrt (r^2/3)) := by
  let z := Real.sqrt (r^2/3)
  have hz : |z|^2 = r^2/3 := by rw [sq_abs, Real.sq_sqrt (by positivity)]
  rcases le_total |t| |z| with h|h
  · apply mul_le_mul_of_nonpos_left (hm h)
    have e := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [hz, sq_abs] at e
    linarith
  · apply mul_le_mul_of_nonneg_left (hm h)
    have e := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [hz, sq_abs] at e
    linarith

private theorem majorant {f : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t) (hm : Radial f)
    {r x L s : ℝ} (hx : |x| ≤ r) (hs : 0 ≤ s) (hl : 0 ≤ L) (hL : 1 ≤ s*L^2) (t : ℝ) :
    3*(t^2*f t) - r^2*f t ≤ cut r r t * f (Real.sqrt (r^2/3)) +
      cut L 0 t * f x + 3*s*(t^4*f t) := by
  have tail : 0 ≤ 3*s*(t^4*f t) := mul_nonneg (by positivity)
    (mul_nonneg (by positivity) (hn t))
  rw [← mul_assoc, ← sub_mul]
  by_cases hr : |t| ≤ r
  · have mid : 0 ≤ cut L 0 t * f x := by
      apply mul_nonneg _ (hn x)
      unfold cut
      by_cases h : t ∈ Icc (-L) L
      · rw [indicator_of_mem h]
        simp only [sq, zero_mul, sub_zero]
        nlinarith
      · rw [indicator_of_not_mem h]
    rw [cut, indicator_of_mem (show t ∈ Icc (-r) r from abs_le.mp hr)]
    exact (center_part hm t r).trans ((le_add_of_nonneg_right mid).trans
      (le_add_of_nonneg_right tail))
  rw [cut, indicator_of_not_mem (show t ∉ Icc (-r) r from fun h => hr (abs_le.mpr h)),
    zero_mul, zero_add]
  apply (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (hn t)).trans
  by_cases ht : |t| ≤ L
  · rw [cut, indicator_of_mem (show t ∈ Icc (-L) L from abs_le.mp ht), zero_pow (by decide),
      sub_zero]
    exact (mul_le_mul_of_nonneg_left (hm (hx.trans (le_of_not_ge hr))) (by positivity)).trans
      (le_add_of_nonneg_right tail)
  rw [cut, indicator_of_not_mem (show t ∉ Icc (-L) L from fun h => ht (abs_le.mpr h)),
    zero_mul, zero_add]
  have hsq : L^2 ≤ t^2 := by
    simpa using pow_le_pow_left₀ hl (le_of_not_ge ht) 2
  have h1 := hL.trans (mul_le_mul_of_nonneg_left hsq hs)
  calc
    _ ≤ (3*t^2*f t)*(s*t^2) := le_mul_of_one_le_right
      (mul_nonneg (by positivity) (hn t)) h1
    _ = _ := by ring

/-- For any radial decreasing version, the lower bound is pointwise, including the endpoints. -/
theorem moment_bound {f : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t) (hm : Radial f)
    (h0 : Integrable f) (h2 : Integrable fun t => t^2 * f t)
    (h4 : Integrable fun t => t^4 * f t)
    (m0 : (∫ t, f t) = 1) (m2 : (∫ t, t^2 * f t) = 1/12)
    (m4 : (∫ t, t^4 * f t) ≤ 1/48)
    {r x : ℝ} (hr : 0 < r) (hr' : r < 1/2) (hx : |x| ≤ r) :
    3 * (1-4*r^2)^2 * Real.sqrt (1-4*r^2) / 32 ≤ f x := by
  let s := 1-4*r^2
  have hs : 0 < s := by unfold s; nlinarith
  let u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs
  have hu2 : u^2 = s := Real.sq_sqrt hs.le
  have hL : 1 ≤ s * (u⁻¹)^2 := by rw [inv_pow, hu2, mul_inv_cancel₀ hs.ne']
  let z := Real.sqrt (r^2/3)
  have h := integral_mono ((h2.const_mul 3).sub (h0.const_mul (r^2)))
    ((((cut_int r r).mul_const (f z)).add ((cut_int u⁻¹ 0).mul_const (f x))).add
      (h4.const_mul (3*s))) (majorant hn hm hx hs.le (inv_pos.mpr hu).le hL)
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [integral_sub (h2.const_mul 3) (h0.const_mul _),
    integral_add (((cut_int r r).mul_const (f z)).add'' ((cut_int u⁻¹ 0).mul_const (f x)))
      (h4.const_mul _),
    integral_add ((cut_int r r).mul_const (f z)) ((cut_int u⁻¹ 0).mul_const (f x)),
    integral_const_mul, integral_const_mul, integral_mul_const, integral_mul_const,
    integral_const_mul, m0, m2, cut_eval hr.le, cut_eval (inv_pos.mpr hu).le] at h
  have hmid : 3*s/16 ≤ 2*(u⁻¹)^3*f x := by
    linarith only [h, mul_le_mul_of_nonneg_left m4 (show 0 ≤ 3*s by positivity),
      show s = 1-4*r^2 from rfl]
  change 3*s^2*u/32 ≤ f x
  rw [inv_pow, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hmid
  have e : s^2*u = s*u^3 := by rw [← hu2]; ring
  rw [mul_assoc 3, e]
  calc
    _ = (3*s/16*u^3)/2 := by ring
    _ ≤ f x := (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr hmid

end A403329Cofinite.Density
