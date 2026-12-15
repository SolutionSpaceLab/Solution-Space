import A403329CofiniteDensityBound
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
open MeasureTheory Set Filter
namespace A403329Cofinite.Density

/-- Lebesgue measure restricted to the closed interval of length one. -/
def uniform : Measure ℝ := volume.restrict (Icc (-(1/2)) (1/2))

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Icc]
  norm_num

theorem uniform_ae : ∀ᵐ u ∂uniform, |u| ≤ 1/2 :=
  (ae_restrict_mem measurableSet_Icc).mono fun _ h => abs_le.mpr h

theorem uniform_interval (g : ℝ → ℝ) :
    (∫ u, g u ∂uniform) = ∫ u in -(1/2)..1/2, g u := by
  rw [uniform, intervalIntegral.integral_of_le (by norm_num : -(1/2 : ℝ) ≤ 1/2),
    integral_Icc_eq_integral_Ioc]

theorem uniform_scale {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) :
    (∫ u, g (a*u) ∂uniform) = |a|⁻¹ * ∫ t in -(|a|/2)..|a|/2, g t := by
  rw [uniform_interval, intervalIntegral.integral_comp_mul_left g ha, smul_eq_mul,
    mul_neg, mul_one_div]
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h, neg_div, neg_neg, inv_neg,
      intervalIntegral.integral_symm (a/2) (-(a/2)), mul_neg, neg_mul]
  · rw [abs_of_pos h]

/-- Initial factor, used only at a nonzero coefficient. -/
def box (a : ℝ) : ℝ → ℝ :=
  (Icc (-(|a|/2)) (|a|/2)).indicator fun _ => |a|⁻¹

/-- Average of translates. In particular a zero coefficient acts as the identity. -/
def step (f : ℝ → ℝ) (a x : ℝ) := ∫ u, f (x-a*u) ∂uniform

theorem box_test {a : ℝ} (ha : a ≠ 0) (g : ℝ → ℝ) :
    (∫ t, g t * box a t) = ∫ u, g (a*u) ∂uniform := by
  unfold box
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator measurableSet_Icc, integral_mul_const, integral_Icc_eq_integral_Ioc,
    uniform_scale ha, intervalIntegral.integral_of_le (neg_le_self (by positivity)), mul_comm]

@[simp] theorem step_zero (f : ℝ → ℝ) : step f 0 = f := by
  ext x
  simp [step]

def window (f : ℝ → ℝ) (h x : ℝ) := ∫ t in x-h..x+h, f t

theorem step_window {a : ℝ} (ha : a ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    step f a x = |a|⁻¹ * window f (|a|/2) x := by
  rw [step, uniform_scale ha (fun t => f (x-t)), intervalIntegral.integral_comp_sub_left,
    sub_neg_eq_add, window]

variable {f : ℝ → ℝ} {a : ℝ}

theorem Radial.even (hm : Radial f) (t : ℝ) : f (-t) = f t :=
  le_antisymm (hm (by rw [abs_neg])) (hm (by rw [abs_neg]))

theorem window_even (hm : Radial f) (h x : ℝ) : window f h (-x) = window f h x := by
  have e := intervalIntegral.integral_comp_neg (a := x-h) (b := x+h) f
  simp_rw [hm.even] at e
  rw [show -(x+h) = -x-h by ring, show -(x-h) = -x+h by ring] at e
  exact e.symm

theorem window_mono (hi : Integrable f) (hm : Radial f) {x y h : ℝ}
    (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : x ≤ y) : window f h y ≤ window f h x := by
  have H (a b : ℝ) : IntervalIntegrable f volume a b := hi.intervalIntegrable
  have hp : IntervalIntegrable (fun t => f (t+h)) volume x y := by
    simpa using (H (x+h) (y+h)).comp_add_right h
  have hn : IntervalIntegrable (fun t => f (t-h)) volume x y := by
    simpa using (H (x-h) (y-h)).comp_sub_right h
  have e := intervalIntegral.integral_mono_on hxy hp hn (fun t ht => hm
    (show |t-h| ≤ |t+h| by
      rw [abs_of_nonneg (add_nonneg (hx.trans ht.1) hh)]
      exact abs_le.mpr ⟨by linarith [ht.1], by linarith⟩))
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right] at e
  rw [← sub_nonpos, window, window,
    intervalIntegral.integral_interval_sub_interval_comm' (H _ _) (H _ _) (H _ _)]
  exact sub_nonpos.mpr e

theorem window_radial (hi : Integrable f) (hm : Radial f) {h : ℝ} (hh : 0 ≤ h) :
    Radial (window f h) := by
  have e (t : ℝ) : window f h |t| = window f h t := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, window_even hm]
  intro x y hxy
  rw [← e x, ← e y]
  exact window_mono hi hm hh (abs_nonneg x) hxy

theorem step_continuous (hi : Integrable f) (ha : a ≠ 0) : Continuous (step f a) := by
  let F := fun b => ∫ t in (0 : ℝ)..b, f t
  have hF : Continuous F := hi.continuous_primitive 0
  have he : step f a = fun x => |a|⁻¹ * (F (x+|a|/2) - F (x-|a|/2)) := by
    ext x
    rw [step_window ha, window]
    exact congrArg (|a|⁻¹ * ·) (intervalIntegral.integral_interval_sub_left
      hi.intervalIntegrable hi.intervalIntegrable).symm
  rw [he]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub
    (hF.comp (continuous_id.sub continuous_const)))

/-- Properties needed to justify pointwise comparisons and finite integrals. -/
structure Shape (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ t, 0 ≤ f t
  mono : Radial f
  supp : ∃ R : ℝ, 0 ≤ R ∧ ∀ t, R < |t| → f t = 0

theorem Shape.bound (hf : Shape f) (t : ℝ) : ‖f t‖ ≤ f 0 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nn t)]
  exact hf.mono (by rw [abs_zero]; exact abs_nonneg _)

theorem Shape.int (hf : Shape f) : Integrable f := by
  obtain ⟨R,_,hR⟩ := hf.supp
  have h : Integrable ((Icc (-R) R).indicator (fun _ => f 0)) :=
    (Continuous.integrableOn_Icc continuous_const).integrable_indicator measurableSet_Icc
  refine h.mono' hf.meas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  by_cases ht : |t| ≤ R
  · rw [indicator_of_mem (show t ∈ Icc (-R) R from abs_le.mp ht)]
    exact hf.bound t
  · rw [indicator_of_not_mem (show t ∉ Icc (-R) R from fun e => ht (abs_le.mpr e)),
      hR t (lt_of_not_ge ht), norm_zero]

theorem box_shape (a : ℝ) : Shape (box a) := by
  have eq (t : ℝ) : box a t = if |t| ≤ |a|/2 then |a|⁻¹ else 0 := by
    simp [box, indicator, abs_le]
  refine ⟨measurable_const.indicator measurableSet_Icc, ?_, ?_, |a|/2, by positivity, ?_⟩
  · intro t
    rw [eq]
    split <;> positivity
  · intro x y h
    rw [eq, eq]
    by_cases hy : |y| ≤ |a|/2
    · rw [if_pos hy, if_pos (h.trans hy)]
    · rw [if_neg hy]
      split <;> positivity
  · intro t ht
    rw [eq, if_neg (not_le.mpr ht)]

theorem Shape.step (hf : Shape f) (a : ℝ) : Shape (Density.step f a) := by
  by_cases ha : a = 0
  · simpa [ha] using hf
  refine ⟨(step_continuous hf.int ha).measurable,
    fun t => integral_nonneg fun _ => hf.nn _, ?_, ?_⟩
  · intro x y hxy
    rw [step_window ha, step_window ha]
    exact mul_le_mul_of_nonneg_left (window_radial hf.int hf.mono (by positivity) hxy)
      (by positivity)
  · obtain ⟨R,hR,e⟩ := hf.supp
    refine ⟨R+|a|/2, by positivity, fun x hx => ?_⟩
    apply integral_eq_zero_of_ae
    filter_upwards [uniform_ae] with u hu
    apply e
    have h := abs_add_le (x-a*u) (a*u)
    rw [sub_add_cancel, abs_mul] at h
    linarith only [hx, h, mul_le_mul_of_nonneg_left hu (abs_nonneg a)]

end A403329Cofinite.Density
