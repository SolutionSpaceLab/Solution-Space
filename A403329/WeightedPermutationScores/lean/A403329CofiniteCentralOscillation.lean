import A403329CofiniteCentralFourier
import A403329CofiniteCentralLattice

/-! Only a single high-frequency budget is needed for each radius. -/
noncomputable section
open MeasureTheory Finset Real
namespace A403329Cofinite
variable {w : Weight} {R n : ℕ} {H h : ℝ}

def TailBudget (w : Weight) (R : ℕ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∃ N : ℕ, ∀ n ≥ N,
    (∫ z in H..(scale w n/2), |phi w n z|) ≤ lower (radius R)/256

theorem wave_gap (w : Weight) (n : ℕ) (k m : ℤ) (z : ℝ) :
    |wave w n k z - wave w n m z| ≤ 2 * |phi w n z| *
      |sin (π*z*(((k:ℝ)-m)/scale w n))| := by
  have he : (2*π*z*argument w n k - 2*π*z*argument w n m)/2 =
      π*z*(((k:ℝ)-m)/scale w n) := by unfold argument; ring
  rw [wave,wave,← mul_sub,cos_sub_cos,he,abs_mul,abs_mul,abs_mul,abs_neg,
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ ≤ |phi w n z| * (2 * 1 * |sin (π*z*(((k:ℝ)-m)/scale w n))|) := by
      gcongr
      exact abs_sin_le_one _
    _ = _ := by ring

private theorem low_width (hH : 0 < H) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, |t| ≤ h → ∀ z ∈ Set.Icc 0 H, 2 * |sin (π*z*t)| ≤ ε := by
  obtain ⟨d,hd,hb⟩ := Metric.continuousAt_iff.mp
    (continuous_sin.continuousAt (x := 0)) (ε/2) (by positivity)
  refine ⟨d/(2*π*H), by positivity, fun t ht z hz => ?_⟩
  have hz' := Set.mem_Icc.mp hz
  have ht' : dist (π*z*t) 0 < d := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_mul,abs_of_pos pi_pos,abs_of_nonneg hz'.1]
    calc
      _ ≤ π*H*(d/(2*π*H)) := by gcongr; exact hz'.2
      _ = d/2 := by field_simp; ring
      _ < d := by linarith
  have := hb ht'
  rw [Real.dist_eq,sin_zero,sub_zero] at this
  linarith

theorem split_oscillation (hw : StrictMono w) (hn : 2 ≤ n) (hH : 0 < H)
    (hL : H ≤ scale w n/2) (k m : ℤ) {ε : ℝ}
    (hlo : ∀ z ∈ Set.Icc 0 H, 2 * |sin (π*z*(((k:ℝ)-m)/scale w n))| ≤ ε) :
    scale w n * |probZ w n k - probZ w n m| ≤
      2 * (H*ε + 2*(∫ z in H..(scale w n/2), |phi w n z|)) := by
  let f := fun z => wave w n k z - wave w n m z
  have hf : Continuous f := (wave_continuous w n k).sub (wave_continuous w n m)
  have a : (∫ z in (0:ℝ)..H, |f z|) ≤ H*ε := by
    have e : H*ε = ∫ _ in (0:ℝ)..H, ε := by
      rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    rw [e]
    refine intervalIntegral.integral_mono_on hH.le (hf.abs.intervalIntegrable _ _)
      intervalIntegrable_const fun z hz => (wave_gap w n k m z).trans ?_
    apply le_trans _ (hlo z hz)
    exact mul_le_mul_of_nonneg_right (by linarith [phi_bound w n z]) (abs_nonneg _)
  have b : (∫ z in H..(scale w n/2), |f z|) ≤
      2*(∫ z in H..(scale w n/2), |phi w n z|) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL (hf.abs.intervalIntegrable _ _)
      ((continuous_const.mul (phi_continuous w n).abs).intervalIntegrable _ _)
      fun z _ => (wave_gap w n k m z).trans ?_
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  rw [show scale w n * |probZ w n k - probZ w n m| =
      |scale w n * (probZ w n k - probZ w n m)| by
        rw [abs_mul,abs_of_pos (scale_pos hw hn)], mul_sub,
    lattice_inversion hw hn, lattice_inversion hw hn, ← mul_sub,
    ← intervalIntegral.integral_sub ((wave_continuous w n k).intervalIntegrable _ _)
      ((wave_continuous w n m).intervalIntegrable _ _), abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (intervalIntegral.abs_integral_le_integral_abs (hH.le.trans hL)).trans
  exact (intervalIntegral.integral_add_adjacent_intervals (hf.abs.intervalIntegrable 0 H)
    (hf.abs.intervalIntegrable H _)).symm.le.trans (add_le_add a b)

theorem oscillation (hw : StrictMono w) (ht : TailBudget w R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N ≥ 2, ∀ n ≥ N, ∀ k m : ℤ,
      |(k:ℝ)-m| ≤ δ*scale w n →
      scale w n * |probZ w n k - probZ w n m| ≤ lower (radius R)/32 := by
  obtain ⟨H,hH,N,hN⟩ := ht
  have hc := lower_pos R
  obtain ⟨δ,hd,hlo⟩ := low_width hH
    (show 0 < lower (radius R)/(128*H) by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (4*H)
  refine ⟨δ,hd,N+K+2,by omega,fun n hn k m hkm => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hL : H ≤ scale w n/2 := by
    have : (K:ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    linarith only [this,hK,scale_linear hw hn₂]
  have he : |((k:ℝ)-m)/scale w n| ≤ δ := by
    rw [abs_div,abs_of_pos (scale_pos hw hn₂),div_le_iff₀ (scale_pos hw hn₂)]
    exact hkm
  apply (split_oscillation hw hn₂ hH hL k m (hlo _ he)).trans
  rw [show H*(lower (radius R)/(128*H)) = lower (radius R)/128 by field_simp; ring]
  linarith only [hN n (by omega)]

#print axioms wave_gap
#print axioms split_oscillation
#print axioms oscillation
end A403329Cofinite