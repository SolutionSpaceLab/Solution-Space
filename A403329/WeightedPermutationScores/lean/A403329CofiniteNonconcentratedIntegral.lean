import A403329CofiniteNonconcentratedMeasure

/-! Integrate the two-term majorant on the whole signed period in z coordinates. -/
noncomputable section
open Real MeasureTheory
namespace A403329Cofinite
variable {w : Weight} {R n : ℕ} {a : ℝ} {S : Set ℝ}

def signedPeriod (w : Weight) (n : ℕ) : Set ℝ :=
  Set.Icc (-(scale w n)/2) (scale w n/2)

def nonconcentratedBound (w : Weight) (a : ℝ) (n : ℕ) : ℝ :=
  n*√(n:ℝ)*exp (-(a*n/2)) + b w 1*(n*√(n:ℝ)) / 2^n

def nonconcentratedMajorant (S : Set ℝ) (a : ℝ) (R n : ℕ) (z : ℝ) : ℝ :=
  S.indicator (fun _ => exp (-(a*n))) z + ((2*(R:ℝ))^n)⁻¹

theorem majorant_nonneg (S : Set ℝ) (a : ℝ) (R n : ℕ) (z : ℝ) :
    0 ≤ nonconcentratedMajorant S a R n z :=
  add_nonneg (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _) (by positivity)

theorem scale_ratio_sqrt (hw : StrictMono w) (hn : 2 ≤ n) :
    scale w n / B w n ≤ n*√(n:ℝ) := by
  rw [scale,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (aspect hw hn).2) (Nat.cast_nonneg _)

theorem scale_geometric_decay (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n) :
    scale w n * ((2*(R:ℝ))^n)⁻¹ ≤ b w 1*(n*√(n:ℝ)) / 2^n := by
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn)
  have hR := hr.1
  have hb : B w n ≤ (R:ℝ)^n*b w 1 := weight_stride hw hr le_rfl (by omega)
  have hL := (div_le_iff₀ hB).mp (scale_ratio_sqrt hw hn)
  calc
    _ ≤ (n*√(n:ℝ)*((R:ℝ)^n*b w 1)) * ((2*(R:ℝ))^n)⁻¹ :=
      mul_le_mul_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp
      ring

theorem majorant_integral (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n)
    (hs : MeasurableSet S)
    (hv : volume S ≤ ENNReal.ofReal (exp (a*n/2) * (scale w n/B w n))) :
    IntegrableOn (nonconcentratedMajorant S a R n) (signedPeriod w n) ∧
      (∫ z in signedPeriod w n, nonconcentratedMajorant S a R n z) ≤
        nonconcentratedBound w a n := by
  have hL := scale_pos hw hn
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn)
  let μ := volume.restrict (signedPeriod w n)
  haveI : IsFiniteMeasure μ := by unfold μ signedPeriod; infer_instance
  have hi : Integrable (S.indicator (fun _ => exp (-(a*n)))) μ :=
    (integrable_const _).indicator hs
  have hj : Integrable (fun _ => ((2*(R:ℝ))^n)⁻¹) μ := integrable_const _
  have hμ : μ.real Set.univ = scale w n := by
    unfold μ signedPeriod
    rw [measureReal_restrict_apply_univ,volume_real_Icc_of_le (by linarith)]
    ring
  have hS : μ.real S ≤ exp (a*n/2) * (scale w n/B w n) := by
    have he : μ S ≤ volume S := Measure.restrict_le_self S
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans hv)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  refine ⟨hi.add hj,?_⟩
  change (∫ z, nonconcentratedMajorant S a R n z ∂μ) ≤ _
  unfold nonconcentratedMajorant nonconcentratedBound
  rw [integral_add hi hj,integral_indicator_const _ hs,integral_const,
    smul_eq_mul,smul_eq_mul,hμ]
  apply add_le_add _ (scale_geometric_decay hw hr hn)
  calc
    _ ≤ exp (a*n/2) * (scale w n/B w n) * exp (-(a*n)) :=
      mul_le_mul_of_nonneg_right hS (exp_pos _).le
    _ = scale w n/B w n * exp (-(a*n/2)) := by
      rw [mul_comm (exp _),mul_assoc,← exp_add,show a*n/2 + -(a*n) = -(a*n/2) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right (scale_ratio_sqrt hw hn) (exp_pos _).le

#print axioms majorant_nonneg
#print axioms scale_ratio_sqrt
#print axioms scale_geometric_decay
#print axioms majorant_integral
end A403329Cofinite
