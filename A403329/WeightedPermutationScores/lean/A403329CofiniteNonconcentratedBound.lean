import A403329CofiniteNonconcentratedPeriod

/-! Choose g, J, W and q in that order. Formula (15) holds on the actual
nonconcentrated set and also gives an integrable control function. -/
noncomputable section
open MeasureTheory Real
namespace A403329Cofinite
variable {w : Weight} {n R h : ℕ} {W : ℝ} {f : ℝ → ℝ}

def NonconcentratedControl (w : Weight) (n h : ℕ) (W : ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (signedPeriod w n) ∧ (∀ z, 0 ≤ f z) ∧
  (∫ z in signedPeriod w n, f z) ≤ nonconcentratedBound w (decay h) n ∧
  ∀ z ∈ nonconcentratedSet w n h W, |phi w n z| ≤ f z

theorem formula15_majorant (hw : StrictMono w) (hr : Ratio w R) (hh : 0 < h) :
    ∃ W₀ ≥ 64*(h:ℝ), ∀ W ≥ W₀, ∃ N : ℕ, ∀ n ≥ N,
      ∃ S : Set ℝ, MeasurableSet S ∧
        volume S ≤ ENNReal.ofReal (exp (decay h*n/2) * (scale w n/B w n)) ∧
        NonconcentratedControl w n h W (nonconcentratedMajorant S (decay h) R n) := by
  have ha : 0 < decay h := by unfold decay; positivity
  obtain ⟨g,hg,hg'⟩ := MultiArc.large_power ha (8*(R:ℝ)) 5
  have hg4 : 4 ≤ g := by omega
  obtain ⟨J,_,h13⟩ := formula13_nat hg4 hr.1
  refine ⟨max (64*(h:ℝ)) (max 2 (4*(J:ℝ))),le_max_left _ _,fun W hW => ?_⟩
  obtain ⟨hW₂,hWJ⟩ := max_le_iff.mp ((le_max_right _ _).trans hW)
  have hJ : (J:ℝ) ≤ W := by linarith [Nat.cast_nonneg (α := ℝ) J]
  obtain ⟨q,hq,hq'⟩ := MultiArc.large_power ha ((J:ℝ)+1) 1
  obtain ⟨N,hN⟩ := formula14_scaled hw hr ha hg4 hg' (by linarith : 1 ≤ W) hq hq'
  refine ⟨N+64,fun n hn => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hL := scale_pos hw hn₂
  obtain ⟨S,hs,hv,hm⟩ := hN n (by omega) _ hL
  obtain ⟨hi,hu⟩ := majorant_integral hw hr hn₂ hs hv
  refine ⟨S,hs,hv,hi,majorant_nonneg _ _ _ _,hu,?_⟩
  rintro z ⟨⟨hz₁,hz₂⟩,hd⟩
  have hz : |z/scale w n| ≤ 1/2 := by
    rw [abs_le,le_div_iff₀ hL,div_le_iff₀ hL]
    constructor <;> linarith only [hz₁,hz₂]
  rcases h13 W hJ n hn₂ w (z/scale w n) with hc|hp
  · have he := phi_dispersed hw (by omega : 64 ≤ n) hh hW₂ hd
    rw [div_mul_cancel₀ _ hL.ne'] at he
    unfold nonconcentratedMajorant
    rw [Set.indicator_of_mem (hm z hz hc)]
    exact le_add_of_le_of_nonneg he (by positivity)
  · rw [div_mul_cancel₀ _ hL.ne'] at hp
    apply le_add_of_nonneg_of_le (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _)
    have hR := hr.1
    rw [← one_div,le_div_iff₀ (by positivity)]
    exact hp

theorem NonconcentratedControl.integral (hf : NonconcentratedControl w n h W f) :
    (∫ z in nonconcentratedSet w n h W, |phi w n z|) ≤
      nonconcentratedBound w (decay h) n := by
  obtain ⟨hi,hp,hu,hd⟩ := hf
  have hs : nonconcentratedSet w n h W ⊆ signedPeriod w n := fun _ hz => hz.1
  have hφ : IntegrableOn (fun z => |phi w n z|) (signedPeriod w n) :=
    (phi_continuous w n).abs.integrableOn_Icc
  apply (setIntegral_mono_on (hφ.mono_set hs) (hi.mono_set hs)
    (nonconcentrated_measurable _ _ _ _) hd).trans
  exact (setIntegral_mono_set hi (Filter.Eventually.of_forall hp)
    (Filter.Eventually.of_forall hs)).trans hu

theorem formula15 (hw : StrictMono w) (hr : Ratio w R) (hh : 0 < h) :
    ∃ W₀ ≥ 64*(h:ℝ), ∀ W ≥ W₀, ∃ N : ℕ, ∀ n ≥ N,
      (∫ z in nonconcentratedSet w n h W, |phi w n z|) ≤
        n*√(n:ℝ)*exp (-(decay h*n/2)) + b w 1*(n*√(n:ℝ)) / 2^n := by
  obtain ⟨W₀,hW₀,he⟩ := formula15_majorant hw hr hh
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨N,hN⟩ := he W hW
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨_,_,_,hc⟩ := hN n hn
  exact hc.integral

#print axioms formula15_majorant
#print axioms NonconcentratedControl.integral
#print axioms formula15
end A403329Cofinite
