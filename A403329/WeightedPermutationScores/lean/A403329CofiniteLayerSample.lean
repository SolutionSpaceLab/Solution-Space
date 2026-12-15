import A403329CofiniteSwap
import A403329CofiniteOutlier

/-! Sampling one residue class, with a lossless list of its exceptions. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n m p k j : ℕ}

theorem sparse_residue (hp : 0 < p) (s : Finset (Fin n)) (hs : s.card ≤ m) :
    ∃ r : Fin p, (s.filter fun i => i.val % p = r.val).card ≤ m / p := by
  by_contra! h
  have he := card_eq_sum_card_fiberwise (s := s) (t := range p) (f := fun i => i.val % p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))
  have hb : (m/p + 1)*p ≤ s.card := by
    calc
      _ = ∑ _r ∈ range p, (m/p + 1) := by simp [mul_comm]
      _ ≤ _ := by
        rw [he]
        exact sum_le_sum fun r hr => h ⟨r,mem_range.mp hr⟩
  exact not_le_of_gt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (m/p))) (hb.trans hs)

theorem preceding_residue (r : Fin p) (hj : p < j) :
    ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ i+p ∧ i % p = r.val := by
  have h := mem_range.mpr r.isLt
  rw [← Nat.image_Ico_mod (j-p) p] at h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  rw [mem_Ico] at hi
  exact ⟨i,by omega,by omega,by omega,he⟩

/-- An exact graph with unused slots set to none, including the case k = 0. -/
theorem padded_graph {α β : Type*} (s : Finset α) (f : α → β) (hs : s.card ≤ k) :
    ∃ l : Fin k → Option (α × β), ∀ i y, (∃ j, l j = some (i,y)) ↔ i ∈ s ∧ f i = y := by
  classical
  let l := fun j : Fin k => if h : j.val < s.card then
    let i := (s.equivFin.symm ⟨j.val,h⟩).val
    some (i,f i) else none
  refine ⟨l,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj⟩
    unfold l at hj
    split at hj
    · rename_i h
      have he := Prod.mk.inj (Option.some.inj hj)
      exact ⟨he.1 ▸ (s.equivFin.symm ⟨j.val,h⟩).property, he.1 ▸ he.2⟩
    · contradiction
  · rintro ⟨hi,rfl⟩
    let a := s.equivFin ⟨i,hi⟩
    refine ⟨⟨a.val,lt_of_lt_of_le a.isLt hs⟩,?_⟩
    simp [l,a]

#print axioms sparse_residue
#print axioms preceding_residue
#print axioms padded_graph
end A403329Cofinite
