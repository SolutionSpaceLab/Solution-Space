import A403329CofiniteNonconcentratedIntegral

/-! The actual nonconcentrated part of a period is measurable. The center is
quantified over all reals, but can be reduced to a compact interval. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
variable {w : Weight} {h n : ℕ} {W ξ z : ℝ}

theorem arcDist_continuous : Continuous arcDist := by
  have step (x y : ℝ) : arcDist x - arcDist y ≤ |x-y| := by
    have ht := arc_triangle x y 0
    rw [sub_zero,sub_zero] at ht
    have hb : arcDist (x-y) ≤ |x-y| := by simpa using round_le (x-y) 0
    linarith only [ht,hb]
  suffices LipschitzWith 1 arcDist from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_sub_le_iff.mpr ⟨step x y,by rw [abs_sub_comm x y]; exact step y x⟩

private theorem crowded_fract {θ : Fin n → ℝ} (hc : Crowded θ h W ξ) :
    Crowded θ h W (Int.fract ξ) := by
  have he : arcSet θ (Int.fract ξ) (W/n/2) = arcSet θ ξ (W/n/2) := by
    ext i
    rw [arc_mem,arc_mem,show θ i - Int.fract ξ = θ i - ξ + ⌊ξ⌋ by
      rw [← Int.self_sub_floor]; ring]
    unfold arcDist
    rw [round_add_intCast,Int.cast_add,add_sub_add_right_eq_sub]
  unfold Crowded misses
  rw [he]
  exact hc

theorem crowded_pairs_closed (w : Weight) (n h : ℕ) (W : ℝ) :
    IsClosed {p : ℝ × ℝ | Crowded (angles w n (p.1/scale w n)) h W p.2} := by
  classical
  let Good := {s : Finset (Fin n) // 64*h^2*(n-s.card) ≤ n}
  let A (i : Fin n) := {p : ℝ × ℝ |
    arcDist (angles w n (p.1/scale w n) i - p.2) ≤ W/n/2}
  have ha (i : Fin n) : IsClosed (A i) := by
    apply isClosed_le _ continuous_const
    apply arcDist_continuous.comp
    unfold angles
    fun_prop
  have he : {p : ℝ × ℝ | Crowded (angles w n (p.1/scale w n)) h W p.2} =
      ⋃ s : Good, ⋂ i ∈ s.val, A i := by
    ext p
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_iInter]
    let s := arcSet (angles w n (p.1/scale w n)) p.2 (W/n/2)
    constructor
    · intro hc
      exact ⟨⟨s,hc⟩,fun _ hi => arc_mem.mp hi⟩
    · rintro ⟨t,ht⟩
      have hsub : t.val ⊆ s := fun i hi => arc_mem.mpr (ht i hi)
      exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
        (Finset.card_le_card hsub) n)).trans t.property
  rw [he]
  exact isClosed_iUnion_of_finite fun _ => isClosed_iInter fun i => isClosed_iInter fun _ => ha i

theorem crowded_compact (w : Weight) (n h : ℕ) (W : ℝ) :
    IsCompact {z ∈ signedPeriod w n | ∃ ξ, Crowded (angles w n (z/scale w n)) h W ξ} := by
  let A := (signedPeriod w n ×ˢ Set.Icc (0:ℝ) 1) ∩
    {p : ℝ × ℝ | Crowded (angles w n (p.1/scale w n)) h W p.2}
  have ha : IsCompact A :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (crowded_pairs_closed w n h W)
  have he : Prod.fst '' A =
      {z ∈ signedPeriod w n | ∃ ξ, Crowded (angles w n (z/scale w n)) h W ξ} := by
    ext x
    constructor
    · rintro ⟨⟨z,ξ⟩,⟨⟨hz,_⟩,hc⟩,rfl⟩
      exact ⟨hz,ξ,hc⟩
    · rintro ⟨hz,ξ,hc⟩
      exact ⟨(x,Int.fract ξ),⟨⟨hz,Int.fract_nonneg ξ,(Int.fract_lt_one ξ).le⟩,
        crowded_fract hc⟩,rfl⟩
  rw [← he]
  exact ha.image continuous_fst

def nonconcentratedSet (w : Weight) (n h : ℕ) (W : ℝ) : Set ℝ :=
  {z ∈ signedPeriod w n | ¬ ∃ ξ, Crowded (angles w n (z/scale w n)) h W ξ}

theorem nonconcentrated_measurable (w : Weight) (n h : ℕ) (W : ℝ) :
    MeasurableSet (nonconcentratedSet w n h W) := by
  have he : nonconcentratedSet w n h W = signedPeriod w n \
      {z ∈ signedPeriod w n | ∃ ξ, Crowded (angles w n (z/scale w n)) h W ξ} := by
    ext x
    simp only [nonconcentratedSet,Set.mem_setOf_eq,Set.mem_diff]
    tauto
  rw [he]
  exact measurableSet_Icc.diff (crowded_compact w n h W).isClosed.measurableSet

#print axioms arcDist_continuous
#print axioms crowded_pairs_closed
#print axioms crowded_compact
#print axioms nonconcentrated_measurable
end A403329Cofinite
