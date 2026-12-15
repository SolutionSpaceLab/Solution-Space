import A403329CofiniteDensityWindow

noncomputable section
open MeasureTheory Set Filter
namespace A403329Cofinite.Density
variable {f g : ℝ → ℝ}

/-- Includes polynomial moments and bounded Borel functions. -/
def BoundedLocally (g : ℝ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ x, |x| ≤ R → ‖g x‖ ≤ C

theorem bounded_cont (hg : Continuous g) : BoundedLocally g := by
  intro R
  obtain ⟨C,h⟩ := isCompact_Icc (a := -R) (b := R) |>.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun x hx => h x (abs_le.mp hx)⟩

theorem Shape.int_pow (hf : Shape f) (k : ℕ) : Integrable fun x => x^k * f x := by
  obtain ⟨R,_,hR⟩ := hf.supp
  refine (hf.int.const_mul (R^k)).mono' ((measurable_id.pow_const k).mul
    hf.meas).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf.nn _)]
  rcases le_or_gt |t| R with h|h
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (hf.nn _)
  · simp [hR _ h]

/-- A common domination argument before and after translating the real integration variable. -/
private theorem joint (hf : Shape f) (hg : Measurable g) (hb : BoundedLocally g) (c d : ℝ) :
    Integrable (fun p : ℝ × ℝ => g (p.1+c*p.2) * f (p.1-d*p.2)) (volume.prod uniform) := by
  obtain ⟨R,_,hR⟩ := hf.supp
  let S := R+|d|/2
  obtain ⟨C,hC⟩ := hb (S+|c|/2)
  have h : Integrable ((Icc (-S) S).indicator (fun _ => |C| * f 0)) :=
    (Continuous.integrableOn_Icc continuous_const).integrable_indicator measurableSet_Icc
  refine (h.mul_prod (integrable_const (μ := uniform) (1 : ℝ))).mono' ?_ ?_
  · exact ((hg.comp (measurable_fst.add (measurable_const.mul measurable_snd))).mul
      (hf.meas.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))).aestronglyMeasurable
  · have hu : ∀ᵐ p : ℝ × ℝ ∂volume.prod uniform, |p.2| ≤ 1/2 :=
      Measure.quasiMeasurePreserving_snd.ae uniform_ae
    filter_upwards [hu] with p hp
    rw [mul_one]
    have mul_bound (a : ℝ) : |a*p.2| ≤ |a|/2 := by
      rw [abs_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    by_cases ht : |p.1| ≤ S
    · rw [indicator_of_mem (show p.1 ∈ Icc (-S) S from abs_le.mp ht), norm_mul]
      exact mul_le_mul ((hC _ ((abs_add_le _ _).trans
        (add_le_add ht (mul_bound c)))).trans (le_abs_self _))
        (hf.bound _) (norm_nonneg _) (abs_nonneg _)
    · have e := abs_add_le (p.1-d*p.2) (d*p.2)
      rw [sub_add_cancel] at e
      have h' : R < |p.1-d*p.2| := by
        unfold S at ht
        linarith only [e, ht, mul_bound d]
      rw [indicator_of_not_mem (show p.1 ∉ Icc (-S) S from fun h => ht (abs_le.mpr h)),
        hR _ h', mul_zero, norm_zero]

/-- Push a test through one convolution, conditioning on the new uniform coordinate. -/
theorem step_test (hf : Shape f) (hg : Measurable g) (hb : BoundedLocally g) (a : ℝ) :
    (∫ t, g t * step f a t) = ∫ u, ∫ y, g (y+a*u) * f y ∂volume ∂uniform := by
  have hi : Integrable (Function.uncurry (fun t u => g t * f (t-a*u))) (volume.prod uniform) := by
    simpa only [zero_mul, add_zero, Function.uncurry_def] using joint hf hg hb 0 a
  unfold step
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [← integral_add_right_eq_self (μ := volume) (fun t => g t * f (t-a*u)) (a*u)]
  simp only [add_sub_cancel_right]

/-- The other conditioning order is useful for moments. -/
theorem step_cont_test (hf : Shape f) (hg : Continuous g) (a : ℝ) :
    (∫ t, g t * step f a t) = ∫ y, (∫ u, g (y+a*u) ∂uniform) * f y := by
  have hi : Integrable (Function.uncurry (fun y u => g (y+a*u) * f y)) (volume.prod uniform) := by
    simpa only [zero_mul, sub_zero, Function.uncurry_def] using
      joint hf hg.measurable (bounded_cont hg) a 0
  rw [step_test hf hg.measurable (bounded_cont hg), ← integral_integral_swap hi]
  simp_rw [integral_mul_const]

end A403329Cofinite.Density
