import A403329CofiniteLayerSharpPhase

/-! At level zero the phase at index zero fixes a reference for every position. -/
noncomputable section
open MeasureTheory Finset
namespace A403329Cofinite
namespace SharpLayer
variable {w : Weight} {n R : ℕ} {W δ u : ℝ}

theorem zero_phase (hu : u ∈ frequencies w n 0 δ) (i : Fin n) :
    arcDist (u*b w i) ≤ 2*δ := by
  obtain ⟨_,ξ,hξ⟩ := hu
  have he : arcSet (angles w n u) ξ δ = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,Fintype.card_fin]
    unfold misses at hξ
    omega
  have hall (j : Fin n) : j ∈ arcSet (angles w n u) ξ δ := he.symm ▸ mem_univ j
  simpa using arc_gap (hall ⟨0,Nat.zero_lt_of_lt i.isLt⟩) (hall i)

theorem zero_measure (hw : StrictMono w) (hr : Ratio w R) (hW : 1 ≤ W)
    (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hn₂ : 2 ≤ n) :
    volume (frequencies w n 0 (W/n)) ≤ ENNReal.ofReal (64*b w 1*(W/n)/B w n) := by
  have hR : (0:ℝ) < R := by have := hr.1; positivity
  have h₀ : 0 < W := zero_lt_one.trans_le hW
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn₂)
  have he : 4*(W/n) ≤ 1/(4*(R:ℝ)^1) := by
    have hq : (R:ℝ)^2 ≤ n := by exact_mod_cast hn
    rw [pow_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hn',hq,sq_nonneg (16*W-(R:ℝ))]
  obtain ⟨C,hC,hc⟩ := integer_gap hw (show 0 < 1 by decide)
  rw [b_zero,sub_zero] at hc
  rw [hc]
  apply phase_cover hC hB (by positivity)
  · intro u hu
    rw [← hc]
    exact ⟨hu.1,zero_phase hu ⟨1,by omega⟩⟩
  intro u hu v hv hs
  rw [← hc] at hs
  have hhalf : |u-v| * B w n ≤ 1/2 := by
    apply sampled_half_turn hw hr hn₂ (0 : Fin 1) (hs.trans he)
    intro i _
    rw [sub_mul]
    exact (arc_sub (zero_phase hu i) (zero_phase hv i)).trans
      (by linarith only [he])
  exact unwrap hB.le (zero_phase hu ⟨n-1,by omega⟩) (zero_phase hv ⟨n-1,by omega⟩) hhalf

end SharpLayer
#print axioms SharpLayer.zero_phase
#print axioms SharpLayer.zero_measure
end A403329Cofinite
