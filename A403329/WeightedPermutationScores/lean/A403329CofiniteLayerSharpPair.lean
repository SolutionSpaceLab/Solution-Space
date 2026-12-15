import A403329CofiniteLayerSharpPhase

/-! With at most m exceptions the two extreme good indices cost only
(m+1)^2 possibilities, independently of the length n. -/
noncomputable section
open MeasureTheory Finset
namespace A403329Cofinite
namespace SharpLayer
variable {n m : ℕ} {w : Weight} {δ : ℝ}

theorem extremes (G : Finset (Fin n)) (hc : 2 ≤ G.card) (hm : n ≤ G.card + m) :
    ∃ i ∈ G, ∃ j ∈ G, i.val < j.val ∧ i.val ≤ m ∧ n ≤ j.val+1+m := by
  have h : G.Nonempty := card_pos.mp (by omega)
  let i := G.min' h
  let j := G.max' h
  have hsub : G.image Fin.val ⊆ Icc i.val j.val := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨G.min'_le a ha,G.le_max' a ha⟩
  have hlen := card_le_card hsub
  rw [Nat.card_Icc,card_image_of_injective _ Fin.val_injective] at hlen
  exact ⟨i,min'_mem _ _,j,max'_mem _ _,by omega,by omega,by omega⟩

theorem gap_measure (hw : StrictMono w) {i j : ℕ} (hij : i < j) (hδ : 0 ≤ δ) :
    volume {u : ℝ | |u| ≤ 1/2 ∧ arcDist (u*(b w j-b w i)) ≤ 2*δ} ≤
      ENNReal.ofReal (64*δ) := by
  obtain ⟨C,hC,hc⟩ := integer_gap hw hij
  rw [hc]
  have hp : (0:ℝ) < C := by positivity
  apply (phase_cover hC hp hδ _ (fun _ h => h) (fun _ _ _ _ h => h)).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hp]
  exact le_of_eq (by ring)

theorem pair_measure (hw : StrictMono w) (hm : 2*m+2 ≤ n) (hδ : 0 ≤ δ) :
    volume (frequencies w n m δ) ≤ ENNReal.ofReal (((m:ℝ)+1)^2*(64*δ)) := by
  let ι := Fin (m+1) × Fin (m+1)
  let E := fun p : ι => {u : ℝ | |u| ≤ 1/2 ∧
    arcDist (u*(b w (n-1-p.2.val) - b w p.1.val)) ≤ 2*δ}
  have hsub : frequencies w n m δ ⊆ ⋃ p, E p := by
    rintro u ⟨hu,ξ,hξ⟩
    unfold misses at hξ
    obtain ⟨i,hi,j,hj,_,hl,hr⟩ := extremes (arcSet (angles w n u) ξ δ)
      (by omega) (m := m) (by omega)
    let p : ι := (⟨i.val,by omega⟩,⟨n-1-j.val,by omega⟩)
    refine Set.mem_iUnion.mpr ⟨p,hu,?_⟩
    change arcDist (u*(b w (n-1-(n-1-j.val)) - b w i.val)) ≤ 2*δ
    rw [show n-1-(n-1-j.val) = j.val by omega]
    exact arc_gap hi hj
  have hvol (p : ι) : volume (E p) ≤ ENNReal.ofReal (64*δ) :=
    gap_measure hw (show p.1.val < n-1-p.2.val by omega) hδ
  apply (measure_mono hsub).trans
  apply (measure_iUnion_fintype_le volume E).trans
  apply (sum_le_sum (fun p _ => hvol p)).trans
  simp only [sum_const,card_univ,nsmul_eq_mul,ι,Fintype.card_prod,Fintype.card_fin]
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [show ((m:ℝ)+1)^2 = (↑((m+1)*(m+1) : ℕ):ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast]

end SharpLayer
#print axioms SharpLayer.extremes
#print axioms SharpLayer.gap_measure
#print axioms SharpLayer.pair_measure
end A403329Cofinite
