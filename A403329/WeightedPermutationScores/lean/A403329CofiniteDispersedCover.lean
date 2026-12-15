import A403329CofiniteOutlier

/-! Closed arcs and the residual set for (13). -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n J : ℕ} {θ : Fin n → ℝ} {γ τ W : ℝ}

/-- The exceptional set is a set of positions, so equal phases retain multiplicity. -/
def Covers (θ : Fin n → ℝ) (J : ℕ) (W γ : ℝ) : Prop :=
  ∃ ξ : Fin J → ℝ, ∃ E : Finset (Fin n), (E.card : ℝ) ≤ γ*n ∧
    ∀ i, i ∉ E → ∃ a, arcDist (θ i - ξ a) ≤ W/n

/-- At each removal the cardinality budget drops by at least one unit of b.
If no arc needs removal, the unused centers can be filled arbitrarily. -/
theorem greedy_arcs (θ : Fin n → ℝ) (r : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (J : ℕ) (s : Finset (Fin n)) (hs : (s.card : ℝ) ≤ J*b) :
    ∃ ξ : Fin J → ℝ, ∃ t : Finset (Fin n),
      (∀ i ∈ s, i ∉ t → ∃ a, arcDist (θ i - ξ a) ≤ r) ∧
      ∀ c : ℝ, ((t ∩ arcSet θ c r).card : ℝ) ≤ b := by
  induction J generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hs
    refine ⟨fun _ => 0, s, fun i hi h => (h hi).elim, fun c => ?_⟩
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hs.trans hb)
  | succ j ih =>
    by_cases h : ∀ c : ℝ, ((s ∩ arcSet θ c r).card : ℝ) ≤ b
    · exact ⟨fun _ => 0, s, fun i hi hi' => (hi' hi).elim, h⟩
    push_neg at h
    obtain ⟨c, hc⟩ := h
    let d := s ∩ arcSet θ c r
    have hd : d ⊆ s := inter_subset_left
    have hrest : ((s \ d).card : ℝ) ≤ j*b := by
      rw [card_sdiff hd, Nat.cast_sub (card_le_card hd)]
      rw [Nat.cast_succ] at hs
      change b < (d.card : ℝ) at hc
      linarith only [hs, hc]
    obtain ⟨ξ, t, hcov, ht⟩ := ih (s \ d) hrest
    refine ⟨Fin.cons c ξ, t, ?_, ht⟩
    intro i hi hi'
    by_cases hmem : i ∈ d
    · exact ⟨0, by simpa only [Fin.cons_zero] using arc_mem.mp (mem_inter.mp hmem).2⟩
    obtain ⟨a, ha⟩ := hcov i (mem_sdiff.mpr ⟨hi, hmem⟩) hi'
    exact ⟨a.succ, by simpa only [Fin.cons_succ] using ha⟩

theorem sparse_of_not_covers (hτ : 0 < τ) (hJ : 1 ≤ (J : ℝ)*τ)
    (hc : ¬ Covers θ J W γ) :
    ∃ s : Finset (Fin n), γ*n < (s.card : ℝ) ∧
      ∀ c : ℝ, ((s ∩ arcSet θ c (W/n)).card : ℝ) ≤ τ*n := by
  have h : ((univ : Finset (Fin n)).card : ℝ) ≤ J*(τ*n) := by
    rw [card_univ, Fintype.card_fin, ← mul_assoc]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) hJ
  obtain ⟨ξ, s, hcov, hs⟩ := greedy_arcs θ (W/n) (by positivity) J univ h
  exact ⟨s, lt_of_not_ge fun he => hc ⟨ξ, s, he, fun i => hcov i (mem_univ i)⟩, hs⟩

#print axioms greedy_arcs
#print axioms sparse_of_not_covers
end A403329Cofinite
