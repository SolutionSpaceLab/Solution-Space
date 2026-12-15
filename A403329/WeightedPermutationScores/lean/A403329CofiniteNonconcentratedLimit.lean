import A403329CofiniteNonconcentratedBound
import Mathlib.Analysis.SpecificLimits.Normed

/-! Vanishing of (15) and restriction to the far positive interval. -/
noncomputable section
open MeasureTheory Real Filter
open scoped Topology
namespace A403329Cofinite
variable {w : Weight} {n R h : ℕ} {a W : ℝ}

private theorem sqrt_decay {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => n*√(n:ℝ)/r^n) atTop (𝓝 0) := by
  have hr' : 0 < r := zero_lt_one.trans hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hr) (fun n => ?_) (fun n => ?_)
  · dsimp
    positivity
  · have he : √(n:ℝ) ≤ n := by
      rw [Real.sqrt_le_iff]
      refine ⟨Nat.cast_nonneg _,?_⟩
      by_cases hn : n = 0
      · simp [hn]
      have : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans_eq (sq _).symm)
      (by positivity)

theorem nonconcentratedBound_tendsto (w : Weight) (ha : 0 < a) :
    Tendsto (nonconcentratedBound w a) atTop (𝓝 0) := by
  have h₁ := sqrt_decay (one_lt_exp_iff.mpr (by positivity : 0 < a/2))
  have h₂ := (sqrt_decay (by norm_num : (1:ℝ) < 2)).const_mul (b w 1)
  have ht := h₁.add h₂
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  unfold nonconcentratedBound
  rw [← exp_nat_mul,show n*(a/2) = a*n/2 by ring,exp_neg,div_eq_mul_inv,
    ← mul_div_assoc]

theorem formula15_tendsto (hw : StrictMono w) (hr : Ratio w R) (hh : 0 < h) :
    ∃ W₀ ≥ 64*(h:ℝ), ∀ W ≥ W₀,
      Tendsto (fun n => ∫ z in nonconcentratedSet w n h W, |phi w n z|) atTop (𝓝 0) := by
  obtain ⟨W₀,hW₀,he⟩ := formula15 hw hr hh
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  have ha : 0 < decay h := by unfold decay; positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (nonconcentratedBound_tendsto w ha)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    (eventually_atTop.mpr (he W hW))

theorem outer_subset_signedPeriod (hw : StrictMono w) (hn : 2 ≤ n) :
    outer w n ⊆ signedPeriod w n := by
  have hL := scale_pos hw hn
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn)
  intro z hz
  have hz' : 0 < z := lt_trans (by positivity) hz.1
  exact ⟨by linarith,hz.2⟩

/-- Any sufficiently large fixed width works, before imposing separation. -/
theorem nonconcentratedAt_of_ratio (hw : StrictMono w) (hr : Ratio w R) (hh : 0 < h) :
    ∃ W₀ ≥ 64*(h:ℝ), ∀ W ≥ W₀, NonconcentratedAt w R h W := by
  have ha : 0 < decay h := by unfold decay; positivity
  have ht := nonconcentratedBound_tendsto w ha
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (ht.eventually (eventually_lt_nhds (div_pos (lower_pos R) (by norm_num : (0:ℝ) < 1024))))
  obtain ⟨W₀,hW₀,he⟩ := formula15_majorant hw hr hh
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨N,hN⟩ := he W hW
  refine ⟨N+k+2,fun n hn => ?_⟩
  obtain ⟨S,_,_,hi,hp,hu,hd⟩ := hN n (by omega)
  have hs := outer_subset_signedPeriod hw (by omega : 2 ≤ n)
  refine ⟨nonconcentratedMajorant S (decay h) R n,
    ⟨hi.mono_set hs,fun z _ => hp z,?_⟩,fun z hz hnc => hd z ⟨hs hz,hnc⟩⟩
  exact (setIntegral_mono_set hi (Eventually.of_forall hp) (Eventually.of_forall hs)).trans
    (hu.trans (hk n (by omega)).le)

theorem nonconcentratedContribution (hw : StrictMono w) (hr : Ratio w R) :
    NonconcentratedContribution w R := by
  intro h hh
  obtain ⟨W,_,he⟩ := nonconcentratedAt_of_ratio hw hr hh
  exact ⟨W,he W le_rfl⟩

#print axioms nonconcentratedBound_tendsto
#print axioms formula15_tendsto
#print axioms outer_subset_signedPeriod
#print axioms nonconcentratedAt_of_ratio
#print axioms nonconcentratedContribution
end A403329Cofinite
