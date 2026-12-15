import A403329CofiniteCentralNear
import A403329CofiniteCentralOscillation

/-! Integrate the inner envelope and isolate the remaining outer-band estimate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace A403329Cofinite
variable {w : Weight} {R n : ℕ}

private theorem deriv_tail (D : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -(D/y)) (D/x^2) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : ContinuousAt (fun y => D/(x*y)) x :=
    continuousAt_const.div (continuousAt_const.mul continuousAt_id) (by positivity)
  rw [sq]
  apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
  have he : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  filter_upwards [he,(eventually_gt_nhds hx).filter_mono nhdsWithin_le_nhds] with y h hy
  rw [slope_def_field]
  field_simp [sub_ne_zero.mpr h]
  ring

theorem integrate_envelope {D H L : ℝ} (hD : 0 < D) (hH : 0 < H) (hL : H ≤ L)
    (hb : ∀ z ∈ Set.Icc H L, |phi w n z| ≤ D/z^2) :
    (∫ z in H..L, |phi w n z|) ≤ D/H := by
  have hi : IntervalIntegrable (fun z => D/z^2) volume H L := by
    apply ContinuousOn.intervalIntegrable_of_Icc hL
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun z hz => pow_ne_zero _ (hH.trans_le hz.1).ne')
  apply (intervalIntegral.integral_mono_on hL
    ((phi_continuous w n).abs.intervalIntegrable _ _) hi hb).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => -(D/y))
    (fun x hx => deriv_tail D (hH.trans_le
      (Set.mem_Icc.mp ((Set.uIcc_of_le hL) ▸ hx)).1)) hi]
  have hp := div_pos hD (hH.trans_le hL)
  linarith

theorem band_grows (hw : StrictMono w) (hn : 2 ≤ n) :
    (n:ℝ)/4 ≤ scale w n/(2*B w n) := by
  have hB := B_unit hw hn
  have h : B w n ≤ 2*T w n := by
    have ht : B w n ^ 2 ≤ 2*T w n ^ 2 := T_lower w hn
    nlinarith [T_nn w n]
  rw [le_div_iff₀ (by positivity),scale]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

/-- Outer half-band, after establishing separation from the common phase. -/
def FarEstimate (w : Weight) (R : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, Separated w n η →
    (∫ z in (scale w n/(2*B w n))..(scale w n/2), |phi w n z|) ≤ lower (radius R)/512

theorem tail_of_regions (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hnear : NearEstimates w R) (hfar : FarEstimate w R) : TailBudget w R := by
  obtain ⟨η,hη,j,_,hj⟩ := primitive_separation hw hr hp
  obtain ⟨K,hK⟩ := hfar η hη
  obtain ⟨D,hD,N,hN,hb⟩ := near_envelope hw hr hnear
  have hc := lower_pos R
  let H := D/(lower (radius R)/512)+1
  have hH : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hs : D/H ≤ lower (radius R)/512 := by
    rw [div_le_iff₀ hH',mul_comm,← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  obtain ⟨M,hM⟩ := exists_nat_gt (4*H)
  refine ⟨H,hH',j+K+N+M,fun n hn => ?_⟩
  have hL : H ≤ scale w n/(2*B w n) := by
    apply le_trans _ (band_grows hw (by omega))
    have : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact hM.le.trans this
  have h₁ := integrate_envelope hD hH' hL (fun z hz =>
    hb n (by omega) z (hH.trans hz.1) hz.2)
  have h₂ := hK n (by omega) (hj n (by omega))
  have hi := (phi_continuous w n).abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable H (scale w n/(2*B w n))) (hi.intervalIntegrable _ _)]
  linarith only [h₁,h₂,hs]

#print axioms integrate_envelope
#print axioms tail_of_regions
end A403329Cofinite