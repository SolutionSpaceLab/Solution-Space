import A403329CofiniteLayerSample

/-! Finite interval covers require no measurability of the original fibers. -/
noncomputable section
open MeasureTheory Finset
namespace A403329Cofinite

theorem finite_interval_cover {ι : Type*} [Fintype ι] (F : ι → ℝ → Prop)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i x y, F i x → F i y → y ≤ x → x-y ≤ d) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (Fintype.card ι * (2*d)) ∧
      ∀ i x, F i x → x ∈ S := by
  classical
  have hc (i : ι) : ∃ c : ℝ, ∀ x, F i x → x ∈ Set.Icc (c-d) (c+d) := by
    by_cases he : ∃ y, F i y
    · obtain ⟨y,hy⟩ := he
      refine ⟨y,fun x hx => ?_⟩
      rcases le_total x y with hxy|hyx
      · have := h i y x hy hx hxy
        exact ⟨by linarith,by linarith⟩
      · have := h i x y hx hy hyx
        exact ⟨by linarith,by linarith⟩
    exact ⟨0,fun x hx => (he ⟨x,hx⟩).elim⟩
  choose c hc using hc
  let I := fun i => Set.Icc (c i-d) (c i+d)
  refine ⟨⋃ i, I i,MeasurableSet.iUnion (fun _ => measurableSet_Icc),?_,
    fun i x hx => Set.mem_iUnion.mpr ⟨i,hc i x hx⟩⟩
  apply (measure_iUnion_fintype_le volume I).trans
  have hv (i : ι) : volume (I i) = ENNReal.ofReal (2*d) := by
    unfold I
    rw [Real.volume_Icc]
    congr 1
    ring
  simp only [hv,sum_const,card_univ,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card ι)), ENNReal.ofReal_natCast]

theorem scaled_span {x y t d B : ℝ} {n : ℕ} (ht : 0 < t) (hn : 0 < n)
    (hb : 0 < B) (h : n*(x/t-y/t)*B ≤ d) : x-y ≤ d*(t/n/B) := by
  rw [← sub_div, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ ht] at h
  have hn' : (0:ℝ) < n := by positivity
  rw [div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [h]

#print axioms finite_interval_cover
#print axioms scaled_span
end A403329Cofinite
