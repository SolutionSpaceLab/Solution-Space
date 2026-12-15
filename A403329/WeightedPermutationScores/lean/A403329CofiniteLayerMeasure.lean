import A403329CofiniteLayerCode
import A403329CofiniteLayerCover

/-! Formula (16), uniformly in the scale of the frequency variable. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
variable {n m R : ℕ} {w : Weight} {K W t : ℝ}

def layerConstant (w : Weight) (R : ℕ) (W : ℝ) : ℝ :=
  1024*b w 1*(R:ℝ)^3*W*(b w 1+1)

theorem layerConstant_pos (hw : StrictMono w) (hr : Ratio w R) (hW : 1 ≤ W) :
    0 < layerConstant w R W := by
  have hR := hr.1
  have h₁ : 0 < b w 1 := zero_lt_one.trans_le (b_unit hw (by decide))
  have h : 0 < W := zero_lt_one.trans_le hW
  unfold layerConstant
  positivity

/-- A measurable superset of all points with *some* witnessing center.
Here t = 1 gives u and t = nT gives z. -/
theorem layer_measure_scaled (hw : StrictMono w) (hr : Ratio w R)
    (hK : (R:ℝ)^19 ≤ K) (hW : 1 ≤ W) (ht : 0 < t)
    (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hm : 2*m+2 ≤ n) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (layerConstant w R W * (t/n/B w n)*K^m) ∧
      ∀ z : ℝ, |z/t| ≤ 1/2 → ∀ ξ, misses (angles w n (z/t)) ξ (W/n) ≤ m → z ∈ S := by
  obtain ⟨p,hp,hp',hq,hb⟩ := sample_stride hr.1 hn m
  obtain ⟨hd,he⟩ := sample_resolution hr.1 hW hn' hq
  let C := (base w 1).toNat
  have hc : b w 1 = C := by
    have h : 0 ≤ base w 1 := by exact_mod_cast (show (0:ℝ) ≤ (base w 1:ℝ) from b_nonneg hw 1)
    unfold b C
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  have hC : 0 < C := by
    have h := b_unit hw (show 0 < 1 by decide)
    rw [hc] at h
    exact_mod_cast h
  have hR := hr.1
  have hD : 0 < 8*R^p := by positivity
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw (by omega))
  have h₁ := b_nonneg hw 1
  have h₀ : 0 < W := zero_lt_one.trans_le hW
  let ι := LayerCode n m p (8*R^p) C
  let F := fun (c : ι) (z : ℝ) => LayerFits w W hD c (z/t)
  let d := 4*W*(b w 1+1)*((R:ℝ)^4)^m*(t/n/B w n)
  have hpos : 0 ≤ d := by unfold d; positivity
  have hspan (c : ι) (x y : ℝ) (hx : F c x) (hy : F c y) (hle : y ≤ x) : x-y ≤ d :=
    scaled_span ht (by omega : 0 < n) hB (layerFits_span hw hr hm hW hc he hx hy
      (div_le_div_of_nonneg_right hle ht.le))
  obtain ⟨S,hs,hvol,hmemb⟩ := finite_interval_cover F hpos hspan
  refine ⟨S,hs,hvol.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · have hcount : (Fintype.card ι : ℝ) ≤ 128*b w 1*(R:ℝ)^3*((R:ℝ)^15)^m := by
      rw [hc]
      exact_mod_cast layerCode_card C hR (by omega : 2 ≤ n) hp' hd hb
    calc
      _ ≤ 128*b w 1*(R:ℝ)^3*((R:ℝ)^15)^m * (2*d) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = layerConstant w R W * (t/n/B w n) * ((R:ℝ)^19)^m := by
        unfold d layerConstant
        rw [show (R:ℝ)^19 = (R:ℝ)^15*(R:ℝ)^4 by ring, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hK _)
        (mul_nonneg (layerConstant_pos hw hr hW).le (by positivity))
  · intro z hz ξ hξ
    obtain ⟨c,hc'⟩ := layerFits_exists hD hp hC hz hξ
    exact hmemb c z hc'

/-- Outer Lebesgue measure on the full signed half-period. -/
theorem formula16 (hw : StrictMono w) (hr : Ratio w R) (hK : (R:ℝ)^19 ≤ K)
    (hW : 1 ≤ W) (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hm : 2*m+2 ≤ n) :
    volume {u : ℝ | |u| ≤ 1/2 ∧ ∃ ξ, misses (angles w n u) ξ (W/n) ≤ m} ≤
      ENNReal.ofReal (layerConstant w R W / (n*B w n)*K^m) := by
  obtain ⟨S,_,hs,h⟩ := layer_measure_scaled hw hr hK hW zero_lt_one hn hn' hm
  rw [div_div, ← mul_div_assoc, mul_one] at hs
  apply le_trans _ hs
  apply measure_mono
  rintro u ⟨hu,ξ,hξ⟩
  exact h u (by rwa [div_one]) ξ (by rwa [div_one])

#print axioms layerConstant_pos
#print axioms layer_measure_scaled
#print axioms formula16
end A403329Cofinite
