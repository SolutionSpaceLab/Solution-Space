import A403329CofiniteNonconcentratedLimit
import A403329Cofinite

/-! Theorem A for the standard labels. The analytic estimates are proved above
or supplied by the previously verified standard-label modules. -/
noncomputable section
namespace A403329Cofinite
variable {w : Weight} {R : ℕ}

/-- Separation is still an implication inside OuterCover, not a hypothesis here. -/
theorem outerCover_of_ratio (hw : StrictMono w) (hr : Ratio w R) : OuterCover w R :=
  outerCover_of_nonconcentrated hw hr (nonconcentratedContribution hw hr)

theorem outerLayers_of_ratio (hw : StrictMono w) (hr : Ratio w R) : OuterLayers w R :=
  outerLayers_of_nonconcentrated hw hr (nonconcentratedContribution hw hr)

theorem tailBudget_of_primitive (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w) :
    TailBudget w R :=
  tail_of_outer hw hr hp (outerLayers_of_ratio hw hr)

/-- All central lattice sites at all sufficiently large lengths. -/
theorem central_of_primitive (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ m : ℤ, |argument w n m| ≤ radius R →
      lower (radius R)/2 ≤ scale w n * probZ w n m :=
  central_of_nonconcentrated hw hr hp (nonconcentratedContribution hw hr)

/-- Formula (8) and the resulting coverage threshold for the score. -/
theorem count_and_cover_of_primitive (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w) :
    ∃ N ≥ 2, CountBound w R N ∧ ∀ d : ℕ, threshold w R N ≤ d → Present w d :=
  cover_of_tail hw hr (tailBudget_of_primitive hw hr hp)

theorem theoremA_ratio (hw : StrictMono w) (hr : Ratio w R) :
    Cofinite w ↔ Primitive w :=
  theoremA_of_nonconcentrated hw hr (fun _ => nonconcentratedContribution hw hr)

theorem growth_of_primitive (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w) :
    Superpoly w :=
  growth_of_nonconcentrated hw hr hp (nonconcentratedContribution hw hr)

/-- The real bounded-ratio formulation of (1) in the original entry point. -/
theorem theoremA_bounded (hw : StrictMono w) (hb : BoundedRatios w) :
    (Cofinite w ↔ Primitive w) ∧ (Primitive w → Superpoly w) := by
  obtain ⟨R,hr⟩ := (bounded_iff hw).mp hb
  exact ⟨theoremA_ratio hw hr,growth_of_primitive hw hr⟩

#print axioms outerCover_of_ratio
#print axioms outerLayers_of_ratio
#print axioms tailBudget_of_primitive
#print axioms central_of_primitive
#print axioms count_and_cover_of_primitive
#print axioms theoremA_ratio
#print axioms growth_of_primitive
#print axioms theoremA_bounded
end A403329Cofinite
