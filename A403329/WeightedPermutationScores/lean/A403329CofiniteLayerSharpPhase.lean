import A403329CofiniteSwap
import A403329CofiniteLayer

/-! Closed-arc comparisons and a finite interval cover for a single integer gap. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
namespace SharpLayer

variable {n m : ℕ} {w : Weight} {x y u v a δ : ℝ}

abbrev frequencies (w : Weight) (n m : ℕ) (δ : ℝ) : Set ℝ :=
  {u : ℝ | |u| ≤ 1/2 ∧ ∃ ξ, misses (angles w n u) ξ δ ≤ m}

theorem arc_sub (hx : arcDist x ≤ a) (hy : arcDist y ≤ a) :
    arcDist (x-y) ≤ 2*a := by
  apply (round_le (x-y) (round x - round y)).trans
  rw [Int.cast_sub, show x-y-((round x:ℝ)-round y) = (x-round x)-(y-round y) by ring]
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))

theorem arc_gap {i j : Fin n} {ξ : ℝ}
    (hi : i ∈ arcSet (angles w n u) ξ δ) (hj : j ∈ arcSet (angles w n u) ξ δ) :
    arcDist (u*(b w j-b w i)) ≤ 2*δ := by
  rw [show u*(b w j-b w i) = (angles w n u j-ξ)-(angles w n u i-ξ) by
    unfold angles
    ring]
  exact arc_sub (arc_mem.mp hj) (arc_mem.mp hi)

theorem integer_gap (hw : StrictMono w) {i j : ℕ} (hij : i < j) :
    ∃ C : ℕ, 0 < C ∧ b w j - b w i = C := by
  have h : 0 < base w j - base w i := sub_pos.mpr (sub_lt_sub_right (hw hij) _)
  refine ⟨(base w j - base w i).toNat,by omega,?_⟩
  unfold b
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le, Int.cast_sub]

theorem bin_span (ha : 0 ≤ a) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (he : ⌊(u+1)*a⌋₊ = ⌊(v+1)*a⌋₊) : |u-v| * a ≤ 1 := by
  have hu' : 0 ≤ u+1 := by linarith [(abs_le.mp hu).1]
  have hv' : 0 ≤ v+1 := by linarith [(abs_le.mp hv).1]
  have h := same_bin (mul_nonneg hu' ha) (mul_nonneg hv' ha) he
  rwa [← sub_mul, add_sub_add_right_eq_sub, abs_mul, abs_of_nonneg ha] at h

theorem unwrap {D : ℝ} (hD : 0 ≤ D)
    (hu : arcDist (u*D) ≤ 2*δ) (hv : arcDist (v*D) ≤ 2*δ)
    (hs : |u-v| * D ≤ 1/2) : |u-v| * D ≤ 4*δ := by
  have h := arc_sub hu hv
  rw [← sub_mul, arcDist_eq (by rwa [abs_mul,abs_of_nonneg hD]),
    abs_mul,abs_of_nonneg hD] at h
  linarith only [h]

/-- The first gap C controls the bin. A propagation argument can replace
C by a larger final scale L in the diameter bound. -/
theorem phase_cover {C : ℕ} {L : ℝ} (hC : 0 < C) (hL : 0 < L) (hδ : 0 ≤ δ)
    (E : Set ℝ) (he : ∀ u ∈ E, |u| ≤ 1/2 ∧ arcDist (u*C) ≤ 2*δ)
    (step : ∀ u ∈ E, ∀ v ∈ E, |u-v| * C ≤ 4*δ → |u-v| * L ≤ 4*δ) :
    volume E ≤ ENNReal.ofReal (64*C*δ/L) := by
  let F := fun (k : Fin (8*C)) (u : ℝ) => u ∈ E ∧ ⌊(u+1)*(4*C:ℝ)⌋₊ = k.val
  have hspan (k : Fin (8*C)) (u v : ℝ) (hu : F k u) (hv : F k v) (_ : v ≤ u) :
      u-v ≤ 4*δ/L := by
    obtain ⟨hx,ha⟩ := he u hu.1
    obtain ⟨hy,hb⟩ := he v hv.1
    have h := bin_span (by positivity) hx hy (hu.2.trans hv.2.symm)
    apply (le_abs_self _).trans
    exact (le_div_iff₀ hL).mpr (step u hu.1 v hv.1
      (unwrap (Nat.cast_nonneg C) ha hb (by linarith only [h])))
  obtain ⟨S,_,hs,hmem⟩ := finite_interval_cover F (by positivity) hspan
  apply le_trans (measure_mono (show E ⊆ S from ?_))
  · apply hs.trans
    apply ENNReal.ofReal_le_ofReal
    rw [Fintype.card_fin]
    push_cast
    exact le_of_eq (by ring)
  intro u hu
  obtain ⟨hl,hr⟩ := abs_le.mp (he u hu).1
  have hx : 0 ≤ u+1 := by linarith
  have hk : ⌊(u+1)*(4*C:ℝ)⌋₊ < 8*C := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    linarith only [mul_lt_mul_of_pos_right (show u+1 < 2 by linarith) (by positivity : (0:ℝ) < C)]
  exact hmem ⟨_,hk⟩ u ⟨hu,rfl⟩

end SharpLayer
#print axioms SharpLayer.arc_sub
#print axioms SharpLayer.arc_gap
#print axioms SharpLayer.integer_gap
#print axioms SharpLayer.bin_span
#print axioms SharpLayer.unwrap
#print axioms SharpLayer.phase_cover
end A403329Cofinite
