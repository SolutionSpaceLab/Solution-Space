import A403329CofiniteSwapSplit
import A403329CofiniteCentral

/-! Integration with the central-mass development. OuterCover retains the
measure, exceptional integral, and pointwise first-order bound as inputs. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
variable {w : Weight} {R : ℕ}

theorem near_envelope_proved (hw : StrictMono w) (hr : Ratio w R) :
    ∃ D : ℝ, 0 < D ∧ ∃ N ≥ 2, ∀ n ≥ N, ∀ z : ℝ,
      1 ≤ z → z ≤ scale w n/(2*B w n) → |phi w n z| ≤ D/z^2 :=
  near_envelope hw hr (nearEstimates_proved hw R)

/-- The remaining outer-band inputs when using circular arcs. On each
concentrated frequency one can choose the center used to define its layer. -/
def OuterCover (w : Weight) (R : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A K M W : ℝ, ∃ h : ℕ,
    0 < A ∧ 4 ≤ K ∧ 0 < M ∧ 0 < h ∧ 2*K^16 ≤ h ∧ 64*(h:ℝ) ≤ W ∧
    ∃ N : ℕ, ∀ n ≥ N, Separated w n η →
    ∃ (g : ℝ → ℝ) (S : ℕ → Set ℝ),
      Integrable g (outerVolume w n) ∧ (∀ z ∈ outer w n, 0 ≤ g z) ∧
      (∫ z, g z ∂outerVolume w n) ≤ lower (radius R)/1024 ∧
      (∀ m ≤ n, MeasurableSet (S m) ∧
        (outerVolume w n).real (S m) ≤ A*(T w n/B w n)*K^m) ∧
      ∀ z ∈ outer w n, |phi w n z| ≤ g z ∨
        ∃ ξ : ℝ, let θ := angles w n (z/scale w n)
                 let m := misses θ ξ (W/n)
                 Crowded θ h W ξ ∧ z ∈ S m ∧ |phi w n z| * n ≤ M*((m:ℝ)+1)

theorem outer_of_cover (hw : StrictMono w) (h : OuterCover w R) : OuterLayers w R := by
  intro η hη
  obtain ⟨A,K,M,W,h,hA,hK,hM,hh,hk,hW,N,hs⟩ := h η hη
  refine ⟨A,K,M,hA,hK,hM,N+2,fun n hn hsep => ?_⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨g,S,hi,hg,hb,hm,he⟩ := hs n (by omega) hsep
  refine ⟨g,S,hi,hg,hb,hm,fun z hz => ?_⟩
  rcases he z hz with e|⟨ξ,hc,hz',hf⟩
  · exact Or.inl e
  have hp := phi_concentrated hw hn' hh (by linarith : 0 < K) hk hW hc
  rw [div_mul_cancel₀ z (scale_pos hw hn').ne'] at hp
  exact Or.inr ⟨_,Nat.sub_le _ _,hz',hp,hf⟩

theorem tail_of_outer (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hout : OuterLayers w R) : TailBudget w R :=
  tail_of_regions hw hr hp (nearEstimates_proved hw R) (far_of_layers hw hout)

theorem central_of_outer (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hout : OuterLayers w R) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ m : ℤ, |argument w n m| ≤ radius R →
      lower (radius R)/2 ≤ scale w n * probZ w n m :=
  central_of_tail hw (tail_of_outer hw hr hp hout)

theorem theoremA_of_outer (hw : StrictMono w) (hr : Ratio w R)
    (hout : Primitive w → OuterLayers w R) : Cofinite w ↔ Primitive w :=
  theoremA_of_regions hw hr (nearEstimates_proved hw R) hout

theorem growth_of_outer (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hout : OuterLayers w R) : Superpoly w :=
  growth_of_regions hw hr hp (nearEstimates_proved hw R) hout

#print axioms near_envelope_proved
#print axioms outer_of_cover
#print axioms tail_of_outer
#print axioms central_of_outer
#print axioms theoremA_of_outer
#print axioms growth_of_outer
end A403329Cofinite
