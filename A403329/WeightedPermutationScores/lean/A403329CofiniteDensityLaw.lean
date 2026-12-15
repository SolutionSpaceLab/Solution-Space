import A403329CofiniteDensityMoments

/-! Identification with the actual signed linear combination on the product probability space. -/
noncomputable section
open MeasureTheory Set Filter
namespace A403329Cofinite.Density

abbrev cube (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => uniform

def linear (a : ℕ → ℝ) (n : ℕ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, a i * u i

theorem linear_meas (a : ℕ → ℝ) (n : ℕ) : Measurable (linear a n) :=
  (show Continuous (linear a n) by unfold linear; fun_prop).measurable

variable {g : ℝ → ℝ} {C : ℝ}

private theorem split_cube (a : ℕ → ℝ) (n : ℕ) (hg : Measurable g)
    (hb : ∀ t, ‖g t‖ ≤ C) :
    (∫ u, g (linear a (n+1) u) ∂cube (n+1)) =
    ∫ t, ∫ v, g (linear a n v + a n*t) ∂cube n ∂uniform := by
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p => g (linear a n p.2 + a n*p.1)
  have hG : Integrable G (uniform.prod (cube n)) := by
    apply (integrable_const C).mono'
    · exact (hg.comp (((linear_meas a n).comp measurable_snd).add
        (measurable_const.mul measurable_fst))).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => hb _
  have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ)
    (fun _ => uniform) (Fin.last n)
  refine Eq.trans ?_ ((h.integral_comp' G).trans (integral_prod G hG))
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change g (linear a (n+1) u) =
    g (linear a n (fun i => u ((Fin.last n).succAbove i)) + a n * u (Fin.last n))
  rw [linear, Fin.sum_univ_castSucc, Fin.succAbove_last]
  rfl

/-- Equality of expectations for every bounded Borel test. -/
theorem series_test {a : ℕ → ℝ} (ha : a 0 ≠ 0) (k : ℕ)
    (hg : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) :
    (∫ x, g x * series a k x) = ∫ u, g (linear a (k+1) u) ∂cube (k+1) := by
  induction k generalizing g with
  | zero =>
    rw [series, box_test ha, split_cube a 0 hg hb]
    simp [linear]
  | succ k ih =>
    rw [series, step_test (series_shape a k) hg (fun _ => ⟨C,fun t _ => hb t⟩),
      split_cube a (k+1) hg hb]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    exact ih (g := fun y => g (y+a (k+1)*u))
      (hg.comp (measurable_id.add measurable_const)) (fun _ => hb _)

theorem series_law {a : ℕ → ℝ} (ha : a 0 ≠ 0) (k : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (cube (k+1)).real (linear a (k+1) ⁻¹' s) = ∫ t in s, series a k t := by
  let g := s.indicator (fun _ : ℝ => (1 : ℝ))
  have hb : ∀ t, ‖g t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ s <;> simp [g, ht]
  have h := series_test ha k (g := g) (measurable_const.indicator hs) hb
  have he (t : ℝ) : g t * series a k t = s.indicator (series a k) t := by
    by_cases ht : t ∈ s <;> simp [g, ht]
  have hu (u : Fin (k+1) → ℝ) : g (linear a (k+1) u) =
      (linear a (k+1) ⁻¹' s).indicator (fun _ => (1 : ℝ)) u := by
    by_cases ht : linear a (k+1) u ∈ s <;> simp [g, ht]
  simp_rw [he, hu] at h
  rw [integral_indicator hs, integral_indicator_const _ (hs.preimage (linear_meas a _)),
    smul_eq_mul, mul_one] at h
  exact h.symm

end A403329Cofinite.Density
