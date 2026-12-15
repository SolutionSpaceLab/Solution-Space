import A403329CofiniteNonconcentratedCount

/-! Formula (14) on a full signed period, also in the coordinates z = t u. -/
noncomputable section
open Real MeasureTheory
namespace A403329Cofinite
open MultiArc
variable {w : Weight} {R n g q J D C : ℕ} {a W t : ℝ}

/-- For any admissible resolution the total length costs at most t/B per code. -/
theorem multiArc_cover (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n)
    (hg : 0 < g) (hq : 0 < q) (hD : 0 < D) (hC : 0 < C) (hc : b w 1 = C)
    (hW : 0 ≤ W) (ht : 0 < t) (he : 2*(W/n) + 1/(D:ℝ) ≤ 1/(4*(R:ℝ)^q)) (J : ℕ) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      volume S ≤ ENNReal.ofReal (Fintype.card (Code n g q J D C) * (t/B w n)) ∧
      ∀ z : ℝ, |z/t| ≤ 1/2 → Covers (angles w n (z/t)) J W (1/(g:ℝ)) → z ∈ S := by
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn)
  let F := fun (c : Code n g q J D C) (z : ℝ) => Fits w W hD c (z/t)
  let d := (t/B w n)/2
  have hspan (c) (x y : ℝ) (hx : F c x) (hy : F c y) (hle : y ≤ x) : x-y ≤ d := by
    have hs := fits_span hw hr hn hW hc he hx hy
    rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hle ht.le)),
      ← sub_div,div_mul_eq_mul_div,div_le_iff₀ ht] at hs
    unfold d
    rw [le_div_iff₀ (by norm_num),le_div_iff₀ hB]
    linarith only [hs]
  obtain ⟨S,hs,hv,hm⟩ := finite_interval_cover F (by unfold d; positivity : 0 ≤ d) hspan
  rw [show 2*d = t/B w n by unfold d; ring] at hv
  refine ⟨S,hs,hv,fun z hz hz' => ?_⟩
  obtain ⟨c,hc'⟩ := fits_exists hg hq hD hC hz hz'
  exact hm c z hc'

/-- All parameters are fixed before n. The same N works for every positive scale t. -/
theorem formula14_scaled (hw : StrictMono w) (hr : Ratio w R)
    (ha : 0 < a) (hg : 4 ≤ g) (hg' : 8*(R:ℝ) ≤ exp (a/8)^g)
    (hW : 1 ≤ W) (hq : 1 ≤ q) (hj : (J:ℝ)+1 ≤ exp (a/8)^q) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, 0 < t →
      ∃ S : Set ℝ, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (exp (a*n/2) * (t/B w n)) ∧
        ∀ z : ℝ, |z/t| ≤ 1/2 → Covers (angles w n (z/t)) J W (1/(g:ℝ)) → z ∈ S := by
  let C := (base w 1).toNat
  have hc : b w 1 = C := by
    have h : 0 ≤ base w 1 := by exact_mod_cast (show (0:ℝ) ≤ (base w 1:ℝ) from b_nonneg hw 1)
    unfold b C
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  have hC : 0 < C := by
    have h := b_unit hw (show 0 < 1 by decide)
    rw [hc] at h
    exact_mod_cast h
  obtain ⟨N,hN⟩ := code_count_half ha hq hg' hj C
  obtain ⟨k,hk⟩ := exists_nat_gt ((16*W)^2)
  refine ⟨N+k+(R^q)^2+2,fun n hn t ht => ?_⟩
  have hn' := hk.le.trans (Nat.cast_le.mpr (show k ≤ n by omega))
  have hR := hr.1
  have hD : 0 < 8*R^q := by positivity
  have he := (sample_resolution hR hW hn' (show (R^q)^2 ≤ n by omega)).2
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw (by omega))
  obtain ⟨S,hs,hv,hm⟩ := multiArc_cover hw hr (by omega : 2 ≤ n) (by omega : 0 < g)
    hq hD hC hc (zero_le_one.trans hW) ht he J
  exact ⟨S,hs,hv.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hN n (by omega)) (by positivity))),hm⟩

/-- End bound of (14) in u, for every fixed number and width of arcs. -/
theorem formula14 (hw : StrictMono w) (hr : Ratio w R) (ha : 0 < a)
    (hg : 4 ≤ g) (hg' : 8*(R:ℝ) ≤ exp (a/8)^g) (J : ℕ) (hW : 1 ≤ W) :
    ∃ N : ℕ, ∀ n ≥ N,
      volume {u : ℝ | |u| ≤ 1/2 ∧ Covers (angles w n u) J W (1/(g:ℝ))} ≤
        ENNReal.ofReal (exp (a*n/2)/B w n) := by
  obtain ⟨q,hq,hj⟩ := large_power ha ((J:ℝ)+1) 1
  obtain ⟨N,hN⟩ := formula14_scaled hw hr ha hg hg' hW hq hj
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨S,_,hv,hm⟩ := hN n hn 1 zero_lt_one
  rw [← mul_div_assoc, mul_one] at hv
  apply le_trans _ hv
  apply measure_mono
  rintro u ⟨hu,hc⟩
  exact hm u (by rwa [div_one]) (by rwa [div_one])

#print axioms multiArc_cover
#print axioms formula14_scaled
#print axioms formula14
end A403329Cofinite
