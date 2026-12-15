import A403329CofiniteLayerSharpPair

/-! In the long-span regime, the surviving gap absorbs the initial weight.
The same-code argument uses the sampling estimates from the earlier proof. -/
noncomputable section
open Finset
namespace A403329Cofinite
namespace SharpLayer

variable {w : Weight} {n m R p C D : ℕ} {u v ξ ζ δ W : ℝ}

theorem span_ratio (hw : StrictMono w) (hr : Ratio w R)
    (hbig : 2*b w 1*(R:ℝ)^(4*m) ≤ B w n)
    {i j : ℕ} (hij : i < j) (hi : i ≤ 2*m) (hj : n ≤ j+1+2*m) :
    B w n ≤ 2*(R:ℝ)^(2*m)*(b w j-b w i) := by
  have ht : B w n ≤ (R:ℝ)^(2*m)*b w j :=
    weight_stride hw hr (by omega) (by omega)
  have hl : 2*(R:ℝ)^(2*m)*b w i ≤ B w n := by
    calc
      _ ≤ 2*(R:ℝ)^(2*m)*((R:ℝ)^(2*m)*b w 1) :=
        mul_le_mul_of_nonneg_left (weight_stride hw hr le_rfl (by omega)) (by positivity)
      _ = 2*b w 1*(R:ℝ)^(4*m) := by
        rw [show 4*m = 2*m+2*m by omega,pow_add]
        ring
      _ ≤ _ := hbig
  linarith only [hl,ht]

theorem common_span (hw : StrictMono w) (hr : Ratio w R) (hm : 2*m+2 ≤ n)
    (hbig : 2*b w 1*(R:ℝ)^(4*m) ≤ B w n)
    (hu : misses (angles w n u) ξ δ ≤ m) (hv : misses (angles w n v) ζ δ ≤ m)
    (hs : |u-v| * B w n ≤ 1/2) :
    |u-v| * B w n ≤ 8*δ*(R:ℝ)^(2*m) := by
  let G := arcSet (angles w n u) ξ δ
  let H := arcSet (angles w n v) ζ δ
  change n - G.card ≤ m at hu
  change n - H.card ≤ m at hv
  have hc : n ≤ (G ∩ H).card + 2*m := by
    have hcard : (G ∪ H).card ≤ n := by simpa using card_le_univ (G ∪ H)
    have := card_union_add_card_inter G H
    omega
  obtain ⟨i,hi,j,hj,hij,hl,ht⟩ := extremes (G ∩ H) (by omega) hc
  obtain ⟨hiu,hiv⟩ := mem_inter.mp hi
  obtain ⟨hju,hjv⟩ := mem_inter.mp hj
  have hgap : b w j - b w i ≤ B w n :=
    (sub_le_self _ (b_nonneg hw i)).trans ((b_strict hw).monotone (by omega))
  have hd := unwrap (sub_nonneg.mpr (b_strict hw hij).le)
    (arc_gap hiu hju) (arc_gap hiv hjv)
    ((mul_le_mul_of_nonneg_left hgap (abs_nonneg _)).trans hs)
  apply (mul_le_mul_of_nonneg_left (span_ratio hw hr hbig hij hl ht) (abs_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (R:ℝ)^(2*m))]

theorem fits_span (hw : StrictMono w) (hr : Ratio w R) (hm : 2*m+2 ≤ n)
    (hbig : 2*b w 1*(R:ℝ)^(4*m) ≤ B w n) (hW : 0 ≤ W) (hC : b w 1 = C)
    {hD : 0 < D} {c : LayerCode n m p D C}
    (he : 2*(W/n) + 1/(D:ℝ) ≤ 1/(4*(R:ℝ)^p))
    (hu : LayerFits w W hD c u) (hv : LayerFits w W hD c v) :
    |u-v| * B w n ≤ 8*(W/n)*(R:ℝ)^(2*m) := by
  obtain ⟨hu,hk,ξ,hξ,ha⟩ := hu
  obtain ⟨hv,hl,ζ,hζ,hb⟩ := hv
  apply common_span hw hr hm hbig hξ hζ
  apply sampled_half_turn hw hr (by omega) c.2.1
  · rw [mul_assoc] at hk hl
    have h := bin_span (by positivity) hu hv (hk.trans hl.symm)
    rw [mul_comm (D:ℝ),← mul_assoc,← hC] at h
    exact ((le_div_iff₀ (by positivity : (0:ℝ) < D)).mpr h).trans
      ((le_add_of_nonneg_left (by positivity)).trans he)
  intro i hi
  rw [sub_mul]
  exact (arcRecord_close ha hb (div_nonneg hW (Nat.cast_nonneg _)) i hi).trans he

end SharpLayer
#print axioms SharpLayer.span_ratio
#print axioms SharpLayer.common_span
#print axioms SharpLayer.fits_span
end A403329Cofinite
