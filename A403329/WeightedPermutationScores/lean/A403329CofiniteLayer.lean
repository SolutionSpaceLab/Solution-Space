import A403329CofiniteLayerMeasure

/-! The concentrated-layer input to the outer cover is now a theorem.
Only the separate nonconcentrated contribution is assumed in the corollaries. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
variable {w : Weight} {R h n : ℕ} {W K : ℝ}

theorem layer_threshold_le (hR : 2 ≤ R) : (R:ℝ)^19 ≤ (4*(R:ℝ)^2)^128 := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  calc
    _ ≤ (R:ℝ)^(2*128) := pow_le_pow_right₀ hr (by decide)
    _ = ((R:ℝ)^2)^128 := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by linarith [sq_nonneg (R:ℝ)]) _

theorem crowded_misses_le {θ : Fin n → ℝ} {ξ : ℝ}
    (hh : 0 < h) (hW : 0 ≤ W) (hc : Crowded θ h W ξ) :
    64*misses θ ξ (W/n) ≤ n := by
  have hm : misses θ ξ (W/n) ≤ misses θ ξ (W/n/2) :=
    Nat.sub_le_sub_left (Finset.card_le_card (arc_mono θ ξ (half_le_self (by positivity)))) n
  have hh' : 64 ≤ 64*h^2 := by
    have := Nat.one_le_pow 2 h hh
    omega
  exact (Nat.mul_le_mul hh' hm).trans hc

/-- The sets cover every witness with at most m misses, even without
the inner-arc condition. The other layers can be empty. -/
theorem concentratedLayers (hw : StrictMono w) (hr : Ratio w R)
    (hK : (R:ℝ)^19 ≤ K) (hW : 1 ≤ W) (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) :
    ∃ S : ℕ → Set ℝ, LayerBounds w n (layerConstant w R W) K S ∧
      ∀ z ∈ outer w n, ∀ ξ : ℝ, ∀ m : ℕ, 64*m ≤ n →
        misses (angles w n (z/scale w n)) ξ (W/n) ≤ m → z ∈ S m := by
  have h₂ : 2 ≤ n := by
    have := Nat.pow_le_pow_left hr.1 2
    omega
  have hL := scale_pos hw h₂
  have hT := T_pos hw h₂
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw h₂)
  have hk : 0 ≤ K := (by positivity : (0:ℝ) ≤ (R:ℝ)^19).trans hK
  have ha := layerConstant_pos hw hr hW
  have aux (m : ℕ) : ∃ S : Set ℝ, MeasurableSet S ∧
      (outerVolume w n).real S ≤ layerConstant w R W*(T w n/B w n)*K^m ∧
      ∀ z ∈ outer w n, ∀ ξ : ℝ, 64*m ≤ n →
        misses (angles w n (z/scale w n)) ξ (W/n) ≤ m → z ∈ S := by
    by_cases hm : 64*m ≤ n
    · obtain ⟨S,hs,hv,he⟩ := layer_measure_scaled hw hr hK hW hL hn hn' (by omega : 2*m+2 ≤ n)
      have ht : scale w n/n = T w n := by
        unfold scale
        exact mul_div_cancel_left₀ _ (by positivity)
      rw [ht] at hv
      refine ⟨S,hs,?_,fun z hz ξ _ hξ => ?_⟩
      · have hle : outerVolume w n S ≤ volume S := Measure.restrict_le_self S
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hv)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      · obtain ⟨hu,hu',_⟩ := outer_frequency hw h₂ hz
        exact he z (by rwa [abs_of_pos hu]) ξ hξ
    exact ⟨∅,MeasurableSet.empty,by rw [measureReal_empty]; positivity,
      fun _ _ _ h _ => (hm h).elim⟩
  choose S hS using aux
  exact ⟨S,fun m _ => ⟨(hS m).1,(hS m).2.1⟩,fun z hz ξ m => (hS m).2.2 z hz ξ⟩

theorem concentratedAt_of_ratio (hw : StrictMono w) (hr : Ratio w R)
    (hK : (R:ℝ)^19 ≤ K) (hh : 0 < h) (hW : 1 ≤ W) :
    ConcentratedAt w K h W := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((16*W)^2)
  refine ⟨layerConstant w R W,layerConstant_pos hw hr hW,max (R^2) j,fun n hn => ?_⟩
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
  have ht : (16*W)^2 ≤ (n:ℝ) := hj.le.trans (Nat.cast_le.mpr hn₂)
  obtain ⟨S,hs,he⟩ := concentratedLayers hw hr hK hW hn₁ ht
  refine ⟨S,hs,fun z hz ξ hc => ?_⟩
  exact he z hz ξ _ (crowded_misses_le hh (zero_le_one.trans hW) hc) le_rfl

/-- K₀ depends on R alone. One may always take W₀ = 1. -/
theorem concentratedMeasures (hw : StrictMono w) (hr : Ratio w R) :
    ConcentratedMeasures w ((R:ℝ)^19) :=
  fun _ hK _ _ hh _ => ⟨1,fun _ hW => concentratedAt_of_ratio hw hr hK hh hW⟩

theorem outerCover_of_nonconcentrated (hw : StrictMono w) (hr : Ratio w R)
    (hg : NonconcentratedContribution w R) : OuterCover w R :=
  outerCover_of_contributions hw (concentratedMeasures hw hr) hg

theorem outerLayers_of_nonconcentrated (hw : StrictMono w) (hr : Ratio w R)
    (hg : NonconcentratedContribution w R) : OuterLayers w R :=
  outerLayers_of_contributions hw (concentratedMeasures hw hr) hg

theorem central_of_nonconcentrated (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hg : NonconcentratedContribution w R) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ m : ℤ, |argument w n m| ≤ radius R →
      lower (radius R)/2 ≤ scale w n * probZ w n m :=
  central_of_contributions hw hr hp (concentratedMeasures hw hr) hg

theorem theoremA_of_nonconcentrated (hw : StrictMono w) (hr : Ratio w R)
    (hg : Primitive w → NonconcentratedContribution w R) : Cofinite w ↔ Primitive w :=
  theoremA_of_outer hw hr (fun hp => outerLayers_of_nonconcentrated hw hr (hg hp))

theorem growth_of_nonconcentrated (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hg : NonconcentratedContribution w R) : Superpoly w :=
  growth_of_contributions hw hr hp (concentratedMeasures hw hr) hg

#print axioms layer_threshold_le
#print axioms crowded_misses_le
#print axioms concentratedLayers
#print axioms concentratedAt_of_ratio
#print axioms concentratedMeasures
#print axioms outerCover_of_nonconcentrated
#print axioms outerLayers_of_nonconcentrated
#print axioms central_of_nonconcentrated
#print axioms theoremA_of_nonconcentrated
#print axioms growth_of_nonconcentrated
end A403329Cofinite
