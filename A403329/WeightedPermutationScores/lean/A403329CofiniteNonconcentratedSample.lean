import A403329CofiniteDispersed
import A403329CofiniteLayer

/-! One tag per sampled position. Only the positions tagged none need a phase digit. -/
noncomputable section
open Finset
namespace A403329Cofinite
namespace MultiArc

variable {n q J k D m : ℕ} {δ : ℝ}

def block (q : ℕ) (i : Fin n) : Fin (n/q+1) :=
  ⟨i.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)⟩

/-- The tag array and residue recover the exceptional positions, including in a short last block. -/
def exceptions (r : Fin q) (t : Fin (n/q+1) → Option (Fin J)) : Finset (Fin n) :=
  univ.filter fun i => i.val % q = r.val ∧ t (block q i) = none

def slot (s : Finset (Fin n)) (hs : s.card ≤ k) (i : s) : Fin k :=
  ⟨(s.equivFin i).val, (s.equivFin i).isLt.trans_le hs⟩

theorem pack (s : Finset (Fin n)) (hs : s.card ≤ k) (hD : 0 < D) (θ : Fin n → ℝ) :
    ∃ l : Fin k → Fin D, ∀ i : s, l (slot s hs i) = arcDigit hD (θ i.val) := by
  let l := fun j : Fin k => if h : j.val < s.card then
    arcDigit hD (θ (s.equivFin.symm ⟨j.val,h⟩).val) else ⟨0,hD⟩
  exact ⟨l, fun i => by simp [l,slot]⟩

theorem tag_array (r : Fin q) (f : Fin n → Option (Fin J)) :
    ∃ t : Fin (n/q+1) → Option (Fin J), ∀ i : Fin n, i.val % q = r.val →
      t (block q i) = f i := by
  let t := fun a : Fin (n/q+1) => if h : r.val + q*a.val < n then
    f ⟨r.val + q*a.val,h⟩ else none
  refine ⟨t,fun i hi => ?_⟩
  have he : r.val + q*(i.val/q) = i.val := by rw [← hi,Nat.mod_add_div]
  simp [t,block,he]

def Record (hD : 0 < D) (θ : Fin n → ℝ) (ξ : Fin J → ℝ) (δ : ℝ)
    (r : Fin q) (t : Fin (n/q+1) → Option (Fin J)) (l : Fin k → Fin D) : Prop :=
  (∀ i : Fin n, i.val % q = r.val → ∀ j, t (block q i) = some j →
    arcDist (θ i - ξ j) ≤ δ) ∧
  ∃ hs : (exceptions (n := n) r t).card ≤ k,
    ∀ i : exceptions (n := n) r t, l (slot _ hs i) = arcDigit hD (θ i.val)

theorem record_exists (hD : 0 < D) (hq : 0 < q) {θ : Fin n → ℝ} {ξ : Fin J → ℝ}
    (E : Finset (Fin n)) (hE : E.card ≤ m)
    (hc : ∀ i, i ∉ E → ∃ j, arcDist (θ i - ξ j) ≤ δ) :
    ∃ (r : Fin q) (t : Fin (n/q+1) → Option (Fin J)) (l : Fin (m/q) → Fin D),
      Record hD θ ξ δ r t l := by
  classical
  obtain ⟨r,hr⟩ := sparse_residue hq E hE
  let f := fun i => if h : i ∈ E then (none : Option (Fin J)) else some (hc i h).choose
  obtain ⟨t,ht⟩ := tag_array r f
  let s := exceptions (n := n) r t
  have hs : s.card ≤ m/q := by
    apply le_trans (card_le_card ?_) hr
    intro i hi
    obtain ⟨hi,he⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨?_,hi⟩
    by_contra h
    rw [ht i hi] at he
    simp [f,h] at he
  obtain ⟨l,hl⟩ := pack s hs hD θ
  refine ⟨r,t,l,?_,hs,hl⟩
  intro i hi j hj
  rw [ht i hi] at hj
  by_cases he : i ∈ E
  · simp [f,he] at hj
  · have e : (hc i he).choose = j := by simpa [f,he] using hj
    rw [← e]
    exact (hc i he).choose_spec

theorem record_close {hD : 0 < D} {θ ψ : Fin n → ℝ} {ξ ζ : Fin J → ℝ}
    {r : Fin q} {t : Fin (n/q+1) → Option (Fin J)} {l : Fin k → Fin D}
    (hx : Record hD θ ξ δ r t l) (hy : Record hD ψ ζ δ r t l)
    (ha : ∀ j, arcDigit hD (ξ j) = arcDigit hD (ζ j)) (hδ : 0 ≤ δ)
    (i : Fin n) (hi : i.val % q = r.val) :
    arcDist (θ i - ψ i) ≤ 2*δ + 1/(D:ℝ) := by
  cases e : t (block q i) with
  | some j => exact arcDigit_near hD (ha j) (hx.1 i hi j e) (hy.1 i hi j e)
  | none =>
    have h : i ∈ exceptions (n := n) r t := mem_filter.mpr ⟨mem_univ _, hi,e⟩
    obtain ⟨_,h₁⟩ := hx.2
    obtain ⟨_,h₂⟩ := hy.2
    have he : arcDigit hD (θ i) = arcDigit hD (ψ i) :=
      (h₁ ⟨i,h⟩).symm.trans (h₂ ⟨i,h⟩)
    exact (arcDigit_close hD he).trans (le_add_of_nonneg_left (by positivity))

end MultiArc
#print axioms MultiArc.pack
#print axioms MultiArc.tag_array
#print axioms MultiArc.record_exists
#print axioms MultiArc.record_close
end A403329Cofinite
