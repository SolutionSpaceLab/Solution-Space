import A403329CofiniteLayerDigit
import A403329CofiniteLayerCount
import A403329CofiniteLayerSpread

/-! A code has an initial real bin, a residue, one circular center bin,
and the sparse graph of exterior bins along that residue. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n m p R D C : ℕ} {w : Weight} {u v ξ ζ δ W : ℝ}

def ArcRecord (hD : 0 < D) (θ : Fin n → ℝ) (ξ δ : ℝ) (r : Fin p) (a : Fin D)
    (l : Fin m → Option (Fin n × Fin D)) : Prop :=
  arcDigit hD ξ = a ∧ ∀ i : Fin n, i.val % p = r.val → ∀ y,
    (∃ j, l j = some (i,y)) ↔ i ∉ arcSet θ ξ δ ∧ arcDigit hD (θ i) = y

theorem arcRecord_exists (hD : 0 < D) (hp : 0 < p) {θ : Fin n → ℝ}
    (hm : misses θ ξ δ ≤ m) :
    ∃ (r : Fin p) (a : Fin D) (l : Fin (m/p) → Option (Fin n × Fin D)),
      ArcRecord hD θ ξ δ r a l := by
  obtain ⟨r,hr⟩ := sparse_residue hp (univ \ arcSet θ ξ δ) ((misses_card _ _ _).le.trans hm)
  obtain ⟨l,hl⟩ := padded_graph _ (fun i => arcDigit hD (θ i)) hr
  refine ⟨r,arcDigit hD ξ,l,rfl,fun i hi y => ?_⟩
  simp only [hl,mem_filter,mem_sdiff,mem_univ,true_and,hi,and_true]

theorem arcRecord_close {hD : 0 < D} {θ ψ : Fin n → ℝ}
    {r : Fin p} {a : Fin D} {l : Fin m → Option (Fin n × Fin D)}
    (hθ : ArcRecord hD θ ξ δ r a l) (hψ : ArcRecord hD ψ ζ δ r a l)
    (hδ : 0 ≤ δ) (i : Fin n) (hi : i.val % p = r.val) :
    arcDist (θ i-ψ i) ≤ 2*δ+1/(D:ℝ) := by
  have he (y : Fin D) := (hθ.2 i hi y).symm.trans (hψ.2 i hi y)
  by_cases h : i ∈ arcSet θ ξ δ
  · have hg : i ∈ arcSet ψ ζ δ := by
      by_contra hn
      exact (he _ |>.mpr ⟨hn,rfl⟩).1 h
    exact arcDigit_near hD (hθ.1.trans hψ.1.symm) (arc_mem.mp h) (arc_mem.mp hg)
  · have ht := (he _ |>.mp ⟨h,rfl⟩).2
    exact (arcDigit_close hD ht.symm).trans (le_add_of_nonneg_left (by positivity))

def LayerFits (w : Weight) (W : ℝ) (hD : 0 < D) (code : LayerCode n m p D C)
    (u : ℝ) : Prop :=
  |u| ≤ 1/2 ∧ ⌊(u+1)*D*C⌋₊ = code.1.val ∧
  ∃ ξ, misses (angles w n u) ξ (W/n) ≤ m ∧
    ArcRecord hD (angles w n u) ξ (W/n) code.2.1 code.2.2.1 code.2.2.2

theorem layerFits_exists (hD : 0 < D) (hp : 0 < p) (hC : 0 < C)
    (hu : |u| ≤ 1/2) (hm : misses (angles w n u) ξ (W/n) ≤ m) :
    ∃ code : LayerCode n m p D C, LayerFits w W hD code u := by
  obtain ⟨r,a,l,he⟩ := arcRecord_exists hD hp hm
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have h : ⌊(u+1)*D*C⌋₊ < 2*D*C := by
    have hx : 0 ≤ u+1 := by linarith
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith) (by positivity)) (by positivity)
  exact ⟨(⟨_,h⟩,r,a,l),hu,rfl,ξ,hm,he⟩

private theorem first_bin {k : ℕ} (hD : D = 8*R^p) (hd : 0 < D)
    (hC : b w 1 = C) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (hu' : ⌊(u+1)*D*C⌋₊ = k) (hv' : ⌊(v+1)*D*C⌋₊ = k) :
    |u-v| * b w 1 ≤ 1/(4*(R:ℝ)^p) := by
  have h₁ : 0 ≤ u+1 := by linarith [(abs_le.mp hu).1]
  have h₂ : 0 ≤ v+1 := by linarith [(abs_le.mp hv).1]
  have h := same_bin (by positivity) (by positivity) (hu'.trans hv'.symm)
  rw [show (u+1)*D*C-(v+1)*D*C = (u-v)*C*(D:ℝ) by ring,
    abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at h
  rw [hC]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < D)).mpr h |>.trans
  rw [hD]
  push_cast
  apply one_div_le_one_div_of_le
  · have hr : 0 < R^p := by omega
    exact mul_pos (by norm_num) (by exact_mod_cast hr)
  · linarith [show 0 ≤ (R:ℝ)^p by positivity]

/-- An oriented diameter bound. Interchange the points for the other sign. -/
theorem layerFits_span (hw : StrictMono w) (hr : Ratio w R)
    (hm : 2*m+2 ≤ n) (hW : 1 ≤ W) (hC : b w 1 = C)
    {hd : 0 < 8*R^p} {code : LayerCode n m p (8*R^p) C}
    (he : 2*(W/n) + 1/(↑(8*R^p : ℕ):ℝ) ≤ 1/(4*(R:ℝ)^p))
    (hu : LayerFits w W hd code u) (hv : LayerFits w W hd code v) (hle : v ≤ u) :
    n*(u-v)*B w n ≤ 4*W*(b w 1+1)*((R:ℝ)^4)^m := by
  obtain ⟨hu,hk,ξ,hξ,ha⟩ := hu
  obtain ⟨hv,hl,ζ,hζ,hb⟩ := hv
  have hf := first_bin (R := R) (p := p) rfl hd hC hu hv hk hl
  have hsmall : |u-v| * B w n ≤ 1/2 := by
    apply sampled_half_turn hw hr (by omega) code.2.1 hf
    intro i hi
    rw [sub_mul]
    exact (arcRecord_close ha hb (div_nonneg (by linarith) (Nat.cast_nonneg _)) i hi).trans he
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsmall
  have h := cluster_width hw hr (by omega) (sub_nonneg.mpr hle) hsmall
    (cluster_difference w hm hξ hζ)
  apply h.trans_eq
  rw [← pow_mul, ← pow_mul, show 2*m*2 = 4*m by omega]
  ring

#print axioms arcRecord_exists
#print axioms arcRecord_close
#print axioms layerFits_exists
#print axioms layerFits_span
end A403329Cofinite
