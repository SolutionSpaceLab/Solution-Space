import A403329CofiniteLayerSharpSpan

/-! The sparse codes from the earlier layer proof with the sharper width. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
namespace SharpLayer

theorem long_measure {w : Weight} {n m R : ℕ} {W : ℝ}
    (hw : StrictMono w) (hr : Ratio w R) (hW : 1 ≤ W)
    (hn : R^2 ≤ n) (hn' : (16*W)^2 ≤ (n:ℝ)) (hm : 2*m+2 ≤ n)
    (hbig : 2*b w 1*(R:ℝ)^(4*m) ≤ B w n) :
    volume (frequencies w n m (W/n)) ≤
      ENNReal.ofReal (2048*b w 1*(R:ℝ)^3*(R:ℝ)^(17*m)*(W/n)/B w n) := by
  obtain ⟨p,hp,hp',hq,hb⟩ := sample_stride hr.1 hn m
  obtain ⟨hd,he⟩ := sample_resolution hr.1 hW hn' hq
  obtain ⟨C,hC,hc⟩ := integer_gap hw (show 0 < 1 by decide)
  rw [b_zero,sub_zero] at hc
  have hR := hr.1
  have hD : 0 < 8*R^p := by positivity
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw (by omega))
  have h₀ : 0 < W := zero_lt_one.trans_le hW
  let ι := LayerCode n m p (8*R^p) C
  let F := fun (c : ι) (u : ℝ) => LayerFits w W hD c u
  let d := 8*(W/n)*(R:ℝ)^(2*m)/B w n
  have hpos : 0 ≤ d := by unfold d; positivity
  have hspan (c : ι) (u v : ℝ) (hu : F c u) (hv : F c v) (_ : v ≤ u) : u-v ≤ d :=
    (le_abs_self _).trans ((le_div_iff₀ hB).mpr (fits_span hw hr hm hbig h₀.le hc he hu hv))
  obtain ⟨S,_,hs,hmem⟩ := finite_interval_cover F hpos hspan
  have hsub : frequencies w n m (W/n) ⊆ S := by
    rintro u ⟨hu,ξ,hξ⟩
    obtain ⟨c,h⟩ := layerFits_exists hD hp hC hu hξ
    exact hmem c u h
  have hcount : (Fintype.card ι : ℝ) ≤ 128*b w 1*(R:ℝ)^3*((R:ℝ)^15)^m := by
    rw [hc]
    exact_mod_cast layerCode_card C hR (by omega : 2 ≤ n) hp' hd hb
  apply ((measure_mono hsub).trans hs).trans
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right hcount (by positivity : 0 ≤ 2*d)).trans_eq
  unfold d
  rw [← pow_mul,show 17*m = 15*m+2*m by omega,pow_add]
  ring

end SharpLayer
#print axioms SharpLayer.long_measure
end A403329Cofinite
