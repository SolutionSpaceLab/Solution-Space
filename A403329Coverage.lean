/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Hudi He
-/
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A403329: from interval certificates to arbitrarily long suffixes

Labels are zero-based. A state is stored as a list of eight offsets. The
order of that list is immaterial. Endpoints use a grid of 100000 units.
The theorem `eventual` separates finite certificate data from the proof
that it suffices for every larger length. The external checker supplies
the finite inclusions; this file does not import its output as an axiom.
-/
namespace A403329.Coverage

abbrev State := List ℤ
abbrev Cell := ℤ × ℤ
abbrev Layer := State → List Cell
abbrev Weight := ℕ → ℤ

def first : ℤ := 14265645
def grid : ℤ := 100000
def normal : State := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Tail of length t, starting at offset b. -/
def run (b : ℤ) (t : ℕ) : List ℤ := (List.range t).map fun i : ℕ => b + (i : ℤ)

theorem run_step (b : ℤ) (t : ℕ) :
    run b (t + 1) = b :: (run b t).map (· + 1) := by
  simp [run, List.range_succ_eq_map, Function.comp_def, add_assoc]

/-- Translate to offsets from the next position after choosing each entry. -/
def loss (w : Weight) : List ℤ → ℤ
  | [] => 0
  | a :: xs => a * w xs.length + loss w (xs.map (· - 1))
termination_by xs => xs.length
decreasing_by simp

theorem loss_step (w : Weight) (a : ℤ) (xs : List ℤ) :
    loss w (a :: xs.map (· + 1)) = a * w xs.length + loss w xs := by
  rw [loss]
  simp [Function.comp_def]

/-- The eight chosen offsets and the deterministic part of the alphabet. -/
def labels (s : State) (k : ℕ) := s ++ run 8 (k - 8)

theorem labels_normal (k : ℕ) (hk : 8 ≤ k) : labels normal k = run 0 k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [labels, Nat.add_sub_cancel_left, run, List.range_add,
    List.map_append, List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_ofNat, zero_add]
  rfl

/-- A single edge, verified just by a permutation test on nine integers. -/
def Edge (s : State) (a : ℤ) (t : State) : Prop :=
  t.length = 8 ∧ (a :: t.map (· + 1)).Perm (s ++ [8])

def Hits (w : Weight) (k : ℕ) (s : State) (d : ℤ) : Prop :=
  ∃ xs, List.Perm xs (labels s k) ∧ loss w xs = d

theorem prepend {s t : State} {a d : ℤ} {k : ℕ} {w : Weight}
    (hk : 8 ≤ k) (edge : Edge s a t) (hit : Hits w k t (d - a * w k)) :
    Hits w (k + 1) s d := by
  obtain ⟨xs, perm, hx⟩ := hit
  have hlen : xs.length = k := by
    rw [perm.length_eq]
    simp only [labels, List.length_append, edge.1, run, List.length_map, List.length_range]
    omega
  refine ⟨a :: xs.map (· + 1), ?_, ?_⟩
  · apply ((perm.map (· + 1)).cons a).trans
    unfold labels
    rw [show k + 1 - 8 = k - 8 + 1 by omega, run_step, List.map_append]
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using
      edge.2.append_right ((run 8 (k - 8)).map (· + 1))
  · rw [loss_step, hlen, hx]
    ring

/-- Membership of the rational coordinate z/y in a cell, with y positive. -/
def Inside (c : Cell) (z y : ℤ) : Prop := c.1 * y ≤ z ∧ z ≤ c.2 * y

def Valid (w : Weight) (k : ℕ) (f : Layer) : Prop :=
  ∀ s c, c ∈ f s → ∀ d, Inside c (grid * (d - first)) (w (k-1)) → Hits w k s d

/-- Integer endpoints for a band containing w k / w (k-1), scaled by 10^8. -/
def scale : ℤ := 100000000

def Bounds (w : Weight) (k : ℕ) (b : Cell) : Prop :=
  0 < w (k-1) ∧ 0 < w k ∧ 0 < b.1 ∧ 0 < b.2 ∧
  b.1 * w (k-1) ≤ scale * w k ∧ scale * w k ≤ b.2 * w (k-1)

/-- Rational cover predicate, independent of the length and the weights.
    For a child [u,v], intersect its images under both endpoint ratios.
    The external check uses intervals rounded inward inside these images. -/
def Covers (b : Cell) (prev next : Layer) : Prop :=
  ∀ s c, c ∈ next s → ∀ z y : ℤ, 0 < y → Inside c z y →
    ∃ a t p, Edge s a t ∧ p ∈ prev t ∧
      Inside p (b.1 * (z - a * grid * y)) (scale * y) ∧
      Inside p (b.2 * (z - a * grid * y)) (scale * y)

private theorem child_inside {w : Weight} {k : ℕ} {b p : Cell} {a d : ℤ}
    (h : Bounds w k b)
    (h₁ : Inside p (b.1 * (grid * (d - first) - a * grid * w k)) (scale * w k))
    (h₂ : Inside p (b.2 * (grid * (d - first) - a * grid * w k)) (scale * w k)) :
    Inside p (grid * (d - a * w k - first)) (w (k-1)) := by
  let x := grid * (d - a * w k - first)
  have eq : grid * (d - first) - a * grid * w k = x := by dsimp [x]; ring
  rw [eq] at h₁ h₂
  obtain ⟨hp, hk, _, _, lo, hi⟩ := h
  have pos : 0 < scale * w k := mul_pos (by decide) hk
  change Inside p x (w (k-1))
  have left := mul_le_mul_of_nonneg_right h₁.1 hp.le
  have right := mul_le_mul_of_nonneg_right h₂.2 hp.le
  have left' := mul_le_mul_of_nonneg_right h₂.1 hp.le
  have right' := mul_le_mul_of_nonneg_right h₁.2 hp.le
  constructor
  · apply le_of_mul_le_mul_right _ pos
    rcases le_total 0 x with hx | hx
    · linarith only [left, mul_le_mul_of_nonneg_right lo hx]
    · linarith only [left', mul_le_mul_of_nonpos_right hi hx]
  · apply le_of_mul_le_mul_right _ pos
    rcases le_total 0 x with hx | hx
    · linarith only [right, mul_le_mul_of_nonneg_right hi hx]
    · linarith only [right', mul_le_mul_of_nonpos_right lo hx]

theorem advance {w : Weight} {k : ℕ} {b : Cell} {f g : Layer}
    (hk : 8 ≤ k) (bounds : Bounds w k b) (prev : Valid w k f)
    (step : Covers b f g) : Valid w (k+1) g := by
  intro s c hc d hd
  rw [Nat.add_sub_cancel] at hd
  obtain ⟨a,t,p,edge,hp,h₁,h₂⟩ := step s c hc _ _ bounds.2.1 hd
  exact prepend hk edge (prev t p hp _ (child_inside bounds h₁ h₂))

/-- Lengths 13 to 165 carry separate tables. Entry 165 is reused thereafter.
Only integer comparisons involving the weights have an unbounded index. -/
structure Certificate (w : Weight) (layers : ℕ → Layer) (bands : ℕ → Cell) : Prop where
  seeds : Valid w 13 (layers 13)
  transfer : ∀ j, 13 ≤ j → j ≤ 165 →
    Covers (bands j) (layers j) (layers (min (j+1) 165))
  interval : ∀ j, 13 ≤ j → j ≤ 165 →
    ∃ c ∈ layers j normal, c.1 ≤ 0 ∧ 5 * grid ≤ c.2
  ratios : ∀ k, 13 ≤ k → Bounds w k (bands (min k 165))

variable {w : Weight} {layers : ℕ → Layer} {bands : ℕ → Cell}

theorem propagate (cert : Certificate w layers bands) (k : ℕ) (hk : 13 ≤ k) :
    Valid w k (layers (min k 165)) := by
  induction k, hk using Nat.le_induction with
  | base => exact cert.seeds
  | succ k hk ih =>
    have h := cert.transfer (min k 165) (by omega) (by omega)
    rw [show min (min k 165 + 1) 165 = min (k+1) 165 by omega] at h
    exact advance (by omega) (cert.ratios k hk) ih h

/-- All integers of the expanding standard window have actual permutations. -/
theorem window (cert : Certificate w layers bands) (k : ℕ) (hk : 13 ≤ k)
    (d : ℤ) (hd : first ≤ d) (top : d ≤ first + 5 * w (k-1)) :
    ∃ xs, List.Perm xs (run 0 k) ∧ loss w xs = d := by
  obtain ⟨c, hm, hl, hr⟩ := cert.interval (min k 165) (by omega) (by omega)
  have hp := (cert.ratios k hk).1.le
  have hgrid : 0 ≤ grid := by decide
  have valid := propagate cert k hk
  have hi : Inside c (grid * (d - first)) (w (k-1)) := by
    constructor
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hl hp)
        (mul_nonneg hgrid (sub_nonneg.mpr hd))
    · have htop : d - first ≤ 5 * w (k-1) := by linarith
      calc
        _ ≤ grid * (5 * w (k-1)) := mul_le_mul_of_nonneg_left htop hgrid
        _ = 5 * grid * w (k-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr hp
  have witness := valid normal c hm d hi
  unfold Hits at witness
  rwa [labels_normal k (by omega)] at witness

/-- A growth bound on the weights converts uniform windows into pointwise
    eventual representation, keeping the two quantifiers in their order. -/
theorem eventual (cert : Certificate w layers bands)
    (growth : ∀ j : ℕ, 12 ≤ j → (j : ℤ) ≤ w j)
    (d : ℤ) (hd : 14265644 < d) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ xs, List.Perm xs (run 0 k) ∧ loss w xs = d := by
  refine ⟨d.toNat + 13, ?_⟩
  intro k hk
  apply window cert k (by omega) d
  · unfold first
    omega
  · have h := growth (k-1) (by omega)
    unfold first
    omega

end A403329.Coverage
