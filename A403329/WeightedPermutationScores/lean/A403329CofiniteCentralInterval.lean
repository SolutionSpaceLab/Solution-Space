import A403329CofiniteCentralCoupling

/-! A uniform lower bound on every sufficiently short fixed central window. -/
noncomputable section
open MeasureTheory Filter Finset
open scoped Topology
namespace A403329Cofinite
variable {n R : ℕ} {w : Weight} {h y : ℝ}

theorem radius_margin (R : ℕ) : ∃ r : ℝ, radius R < r ∧ r < 1/2 ∧
    lower (radius R) ≤ 3/2 * lower r := by
  have hc : Continuous (fun x => 3/2 * lower x) := by
    unfold lower
    fun_prop
  have he : ∀ᶠ x in 𝓝 (radius R), lower (radius R) < 3/2 * lower x :=
    hc.continuousAt.eventually (lt_mem_nhds (by
      change lower (radius R) < 3/2 * lower (radius R)
      linarith [lower_pos R]))
  have h₁ := he.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (radius R)))
  have h₂ := (eventually_lt_nhds (radius_ok R).2).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (radius R)))
  have h₃ : ∀ᶠ x in 𝓝[Set.Ioi (radius R)] (radius R), radius R < x := self_mem_nhdsWithin
  obtain ⟨r,hr,hr',hc'⟩ := (h₃.and (h₂.and h₁)).exists
  exact ⟨r,hr,hr',hc'.le⟩

private theorem interval_density (hw : StrictMono w) (hn : 2 ≤ n) (hh : 0 < h)
    (hy : |y| ≤ radius R) {r : ℝ} (hr : radius R + h ≤ r) (hr' : r < 1/2)
    (hl : lower (radius R) ≤ 3/2 * lower r) :
    (3*h/2)*lower (radius R) ≤ ∫ t in Set.Icc (y-3*h/4) (y+3*h/4), comparison w n t := by
  have hx : ∀ t ∈ Set.Icc (y-3*h/4) (y+3*h/4), lower (radius R) ≤ comparison w n t := by
    intro t ht
    have ht' : |t| ≤ r := by
      rcases Set.mem_Icc.mp ht with ⟨a,b⟩
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hy).1],by linarith [(abs_le.mp hy).2]⟩
    apply hl.trans
    unfold lower
    linarith only [comparison_strong hw hn (by linarith [(radius_ok R).1] : 0 < r) hr' ht']
  have hb := setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hx
    (comparison_shape w n).int.integrableOn
  rw [Real.volume_real_Icc_of_le (by linarith)] at hb
  linarith only [hb]

theorem window_lower (hw : StrictMono w) (R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      ∃ N ≥ 2, ∀ n ≥ N, ∀ y : ℝ, |y| ≤ radius R →
        11*h*lower (radius R)/8 ≤ windowProb w n y h := by
  obtain ⟨r,hr,hr',hl⟩ := radius_margin R
  refine ⟨r-radius R, sub_pos.mpr hr, fun h hh hd => ?_⟩
  have hc := lower_pos R
  let K := (h/4)^2 * (h*lower (radius R)/8)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨k,hk'⟩ := exists_nat_gt (1/(6*K)+1)
  refine ⟨k+2,by omega,fun n hn y hy => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hb := interval_density hw hn₂ hh hy (by linarith : radius R+h ≤ r) hr' hl
  have ht := interval_transfer hw hn₂ hh y
  have hc' : (2*(n:ℝ)-1)/(12*n) ≤ 1/6 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk'' : 1/(6*K) < (n:ℝ)-1 := by
    have : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    linarith
  rw [div_lt_iff₀ (by positivity)] at hk''
  have hn' : 0 < (n:ℝ)-1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn₂
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)-1)*(h/4)^2 by positivity)
  unfold K at hk''
  linarith only [ht, hc', hk'', mul_le_mul_of_nonneg_left hb
    (show 0 ≤ ((n:ℝ)-1)*(h/4)^2 by positivity)]

#print axioms radius_margin
#print axioms window_lower
end A403329Cofinite