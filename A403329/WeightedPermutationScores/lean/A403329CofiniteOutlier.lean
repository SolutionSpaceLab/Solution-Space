import A403329CofiniteOutlierBound

/-! Formula (17) discharges the first-order clause of OuterCover.
The two independent sufficient inputs below concern only the layer
measures and the nonconcentrated part of the integral. -/
noncomputable section
open MeasureTheory
namespace A403329Cofinite
variable {w : Weight} {R h : ℕ} {K₀ K W : ℝ}

def OuterBudget (w : Weight) (R n : ℕ) (g : ℝ → ℝ) : Prop :=
  Integrable g (outerVolume w n) ∧ (∀ z ∈ outer w n, 0 ≤ g z) ∧
    (∫ z, g z ∂outerVolume w n) ≤ lower (radius R)/1024

def LayerBounds (w : Weight) (n : ℕ) (A K : ℝ) (S : ℕ → Set ℝ) : Prop :=
  ∀ m ≤ n, MeasurableSet (S m) ∧
    (outerVolume w n).real (S m) ≤ A*(T w n/B w n)*K^m

/-- Exactly the old cover with M and its pointwise inequality removed. -/
def OuterCoverReduced (w : Weight) (R : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A K W : ℝ, ∃ h : ℕ,
    0 < A ∧ 4 ≤ K ∧ 0 < h ∧ 2*K^16 ≤ h ∧ 64*(h:ℝ) ≤ W ∧
    ∃ N : ℕ, ∀ n ≥ N, Separated w n η →
    ∃ (g : ℝ → ℝ) (S : ℕ → Set ℝ), OuterBudget w R n g ∧ LayerBounds w n A K S ∧
      ∀ z ∈ outer w n, |phi w n z| ≤ g z ∨
        ∃ ξ : ℝ, let θ := angles w n (z/scale w n)
                 Crowded θ h W ξ ∧ z ∈ S (misses θ ξ (W/n))

theorem outerCover_iff_reduced (hw : StrictMono w) :
    OuterCover w R ↔ OuterCoverReduced w R := by
  constructor
  · intro hcov η hη
    obtain ⟨A,K,_,W,h,hA,hK,_,hh,hk,hW,N,hs⟩ := hcov η hη
    refine ⟨A,K,W,h,hA,hK,hh,hk,hW,N,fun n hn hsep => ?_⟩
    obtain ⟨g,S,hi,hg,hb,hm,he⟩ := hs n hn hsep
    refine ⟨g,S,⟨hi,hg,hb⟩,hm,fun z hz => ?_⟩
    rcases he z hz with e|⟨ξ,hc,hz',_⟩
    · exact Or.inl e
    exact Or.inr ⟨ξ,hc,hz'⟩
  intro hcov η hη
  obtain ⟨A,K,W,h,hA,hK,hh,hk,hW,N,hs⟩ := hcov η hη
  have hw' : 0 ≤ W := (by positivity : (0:ℝ) ≤ 64*h).trans hW
  refine ⟨A,K,32*(1+W)/η,W,h,hA,hK,by positivity,hh,hk,hW,N+2,fun n hn hsep => ?_⟩
  obtain ⟨g,S,⟨hi,hg,hb⟩,hm,he⟩ := hs n (by omega) hsep
  refine ⟨g,S,hi,hg,hb,hm,fun z hz => ?_⟩
  rcases he z hz with e|⟨ξ,hc,hz'⟩
  · exact Or.inl e
  refine Or.inr ⟨ξ,hc,hz',?_⟩
  rw [mul_comm]
  exact phi_formula17 hw (by omega) hη hsep hz hw' ξ

/-- For each concentrated center use its own miss count. The measurable
supersets may overlap, and need no selected center or minimal count. -/
def ConcentratedAt (w : Weight) (K : ℝ) (h : ℕ) (W : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ S : ℕ → Set ℝ, LayerBounds w n A K S ∧
    ∀ z ∈ outer w n, ∀ ξ : ℝ, let θ := angles w n (z/scale w n)
                              Crowded θ h W ξ → z ∈ S (misses θ ξ (W/n))

def NonconcentratedAt (w : Weight) (R h : ℕ) (W : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∃ g : ℝ → ℝ, OuterBudget w R n g ∧
    ∀ z ∈ outer w n, (¬ ∃ ξ, Crowded (angles w n (z/scale w n)) h W ξ) →
      |phi w n z| ≤ g z

theorem reduced_of_bounds (hK : 4 ≤ K) (hh : 0 < h) (hk : 2*K^16 ≤ h)
    (hW : 64*(h:ℝ) ≤ W) (hm : ConcentratedAt w K h W)
    (hg : NonconcentratedAt w R h W) : OuterCoverReduced w R := by
  obtain ⟨A,hA,N,hs⟩ := hm
  obtain ⟨J,hj⟩ := hg
  refine fun _ _ => ⟨A,K,W,h,hA,hK,hh,hk,hW,max N J,fun n hn _ => ?_⟩
  obtain ⟨S,hS,he⟩ := hs n (le_trans (le_max_left _ _) hn)
  obtain ⟨g,hi,hb⟩ := hj n (le_trans (le_max_right _ _) hn)
  refine ⟨g,S,hi,hS,fun z hz => ?_⟩
  by_cases hc : ∃ ξ, Crowded (angles w n (z/scale w n)) h W ξ
  · obtain ⟨ξ,hξ⟩ := hc
    exact Or.inr ⟨ξ,hξ,he z hz ξ hξ⟩
  exact Or.inl (hb z hz hc)

/-- Enlarging the inner arc only shrinks the nonconcentrated set. -/
theorem NonconcentratedAt.mono {W' : ℝ} (hg : NonconcentratedAt w R h W)
    (hW : W ≤ W') : NonconcentratedAt w R h W' := by
  obtain ⟨N,hs⟩ := hg
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨g,hi,hb⟩ := hs n hn
  refine ⟨g,hi,fun z hz hd => hb z hz ?_⟩
  rintro ⟨ξ,hc⟩
  apply hd
  refine ⟨ξ,?_⟩
  let θ := angles w n (z/scale w n)
  have hr : W/n/2 ≤ W'/n/2 :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hW (Nat.cast_nonneg _)) (by norm_num)
  have hm : misses θ ξ (W'/n/2) ≤ misses θ ξ (W/n/2) :=
    Nat.sub_le_sub_left (Finset.card_le_card (arc_mono θ ξ hr)) n
  exact (Nat.mul_le_mul_left (64*h^2) hm).trans hc

/-- The lower threshold K₀ may be chosen as a function of the ratio bound.
The W threshold may depend on K and h. -/
def ConcentratedMeasures (w : Weight) (K₀ : ℝ) : Prop :=
  ∀ K : ℝ, K₀ ≤ K → 4 ≤ K → ∀ h : ℕ, 0 < h → 2*K^16 ≤ h →
    ∃ W₀ : ℝ, ∀ W ≥ W₀, ConcentratedAt w K h W

/-- For each h it suffices to establish the integral bound at a single width. -/
def NonconcentratedContribution (w : Weight) (R : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → ∃ W : ℝ, NonconcentratedAt w R h W

theorem outerCover_of_contributions (hw : StrictMono w) (hm : ConcentratedMeasures w K₀)
    (hg : NonconcentratedContribution w R) : OuterCover w R := by
  let K := max K₀ 4
  have hK : 4 ≤ K := le_max_right _ _
  have hk : 0 < K := by linarith only [hK]
  obtain ⟨h,hh⟩ := exists_nat_gt (2*K^16)
  have hh' : 0 < h := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2*K^16) hh)
  obtain ⟨U,hu⟩ := hm K (le_max_left _ _) hK h hh' hh.le
  obtain ⟨V,hv⟩ := hg h hh'
  let W := max (64*(h:ℝ)) (max U V)
  have hW : 64*(h:ℝ) ≤ W := le_max_left _ _
  have hUV : max U V ≤ W := le_max_right _ _
  apply (outerCover_iff_reduced hw).mpr
  exact reduced_of_bounds hK hh' hh.le hW (hu W ((le_max_left _ _).trans hUV))
    (hv.mono ((le_max_right _ _).trans hUV))

theorem outerLayers_of_contributions (hw : StrictMono w) (hm : ConcentratedMeasures w K₀)
    (hg : NonconcentratedContribution w R) : OuterLayers w R :=
  outer_of_cover hw (outerCover_of_contributions hw hm hg)

theorem central_of_contributions (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hm : ConcentratedMeasures w K₀) (hg : NonconcentratedContribution w R) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ m : ℤ, |argument w n m| ≤ radius R →
      lower (radius R)/2 ≤ scale w n * probZ w n m :=
  central_of_outer hw hr hp (outerLayers_of_contributions hw hm hg)

theorem theoremA_of_contributions (hw : StrictMono w) (hr : Ratio w R)
    (hm : ConcentratedMeasures w K₀) (hg : NonconcentratedContribution w R) :
    Cofinite w ↔ Primitive w :=
  theoremA_of_outer hw hr (fun _ => outerLayers_of_contributions hw hm hg)

theorem growth_of_contributions (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hm : ConcentratedMeasures w K₀) (hg : NonconcentratedContribution w R) : Superpoly w :=
  growth_of_outer hw hr hp (outerLayers_of_contributions hw hm hg)

#print axioms outerCover_iff_reduced
#print axioms reduced_of_bounds
#print axioms NonconcentratedAt.mono
#print axioms outerCover_of_contributions
#print axioms outerLayers_of_contributions
#print axioms central_of_contributions
#print axioms theoremA_of_contributions
#print axioms growth_of_contributions
end A403329Cofinite
