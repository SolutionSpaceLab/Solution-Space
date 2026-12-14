import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cell counts for right-angle spirolaterals (OEIS A402918)

Lean 4.19.0 and Mathlib v4.19.0
Run with `lake env lean -DwarningAsError=true A402918.lean`.

Brooklyn Appling, [OEIS A402918, revision 11](https://oeis.org/history/view?seq=A402918&v=11).
The walk and eastward ray test below follow the Python program in that revision.
This formalization and its mathematical argument were generated with OpenAI Codex (AI).

A point used as a vertex has its usual integer coordinates. A point `p` used as
a cell index denotes the center `(p.1 + 1/2, p.2 + 1/2)`. Thus the open interval
between integer endpoints contains exactly the centers indexed by the half-open
integer interval. No ray passes through a vertex.

We keep the signed sum along the actual walk. An auxiliary two-edge path to
the same endpoint accounts for a possibly negative part of each block's sum.
Removing this part leaves a nonnegative contribution whose *strict positivity*
we track by unions, so repeated coverage never multiplies the area.

The main theorems are `area_formula` and `generating_function`. The latter
uses the vanishing third differences of the three quadratic subsequences.
-/

namespace A402918

abbrev Point := ℤ × ℤ

inductive Dir
  | east | north | west | south

open Dir

def Dir.left : Dir → Dir
  | east => north
  | north => west
  | west => south
  | south => east

structure Pose where
  pos : Point
  dir : Dir

def start : Pose := ⟨(0, 0), east⟩

def Pose.turn (f : Pose) : Pose := ⟨f.pos, f.dir.left⟩

/-- Move forward by the specified length and then turn left. -/
def Pose.advance (f : Pose) (l : ℤ) : Pose :=
  let (x, y) := f.pos
  let q := match f.dir with
    | east  => (x + l, y)
    | north => (x, y + l)
    | west  => (x - l, y)
    | south => (x, y - l)
  ⟨q, f.dir.left⟩

/-- Signed crossings of the open ray due east from the cell center. -/
def ray (p a b : Point) : ℤ :=
  if a.1 = b.1 ∧ p.1 < a.1 then
    if a.2 ≤ p.2 ∧ p.2 < b.2 then 1
    else if b.2 ≤ p.2 ∧ p.2 < a.2 then -1 else 0
  else 0

abbrev State := Pose × ℤ

def step (p : Point) (l : ℤ) (s : State) : State :=
  let g := s.1.advance l
  (g, s.2 + ray p s.1.pos g.pos)

/-- Position, next heading and accumulated crossings after `t` steps of order `k`. -/
def walk (k : ℕ) (p : Point) : ℕ → State
  | 0 => (start, 0)
  | i + 1 => step p (↑(i % k) + 1) (walk k p i)

/-- Changing the test cell only affects the accumulated crossings. -/
theorem walk_pose (k t : ℕ) (p q : Point) : (walk k p t).1 = (walk k q t).1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [walk, step, ih]

/-! ## Indexing and the stopping rule -/

/-- The positive indices enumerate exactly the positive orders skipping multiples
of four. The extension at zero has order and period zero. -/
def order (n : ℕ) : ℕ := n + (n - 1) / 3

theorem order_enumerates :
    StrictMono order ∧ ∀ k : ℕ, (∃ n : ℕ, 0 < n ∧ order n = k) ↔ k % 4 ≠ 0 := by
  constructor
  · intro i j h
    unfold order
    omega
  · intro k
    constructor
    · rintro ⟨n, hn, rfl⟩
      unfold order
      omega
    · intro hk
      exact ⟨k - k / 4, by omega, by unfold order; omega⟩

theorem index_cases (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, n = 3 * m + 1 ∨ n = 3 * m + 2 ∨ n = 3 * m + 3 :=
  ⟨(n - 1) / 3, by omega⟩

/-- Candidate stopping time for admissible orders. The minimality and
closure required by the OEIS test are proved in `first_return`. -/
def period (k : ℕ) : ℕ := if k % 4 = 2 then 2 * k else 4 * k

def fullWalk (n : ℕ) (p : Point) : State :=
  walk (order n) p (period (order n))

/-- Signed ray sum of the complete spirolateral at a given cell center. -/
def winding (n : ℕ) (p : Point) : ℤ := (fullWalk n p).2

/-- The heading, origin and next length all reset. -/
def reset (k : ℕ) (p : Point) (t : ℕ) : Prop :=
  (walk k p t).1 = start ∧ t % k = 0

def Dir.index : Dir → ℕ
  | .east => 0
  | .north => 1
  | .west => 2
  | .south => 3

theorem walk_heading (k : ℕ) (p : Point) (t : ℕ) :
    (walk k p t).1.dir.index = t % 4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [walk, step, Pose.advance]
    cases h : (walk k p t).1.dir <;>
      simp only [h, Dir.left, Dir.index] at ih ⊢ <;> omega

/-- The explicit period in the walk equals the first joint reset time
for the heading and step length alone. -/
theorem period_eq_lcm {k : ℕ} (hk : k % 4 ≠ 0) : period k = Nat.lcm k 4 := by
  unfold Nat.lcm period
  rw [Nat.gcd_comm, Nat.gcd_rec 4 k]
  have cases : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases cases with h | h | h <;> rw [h] <;>
    norm_num [show Nat.gcd 2 4 = 2 by decide, show Nat.gcd 3 4 = 1 by decide] <;> omega

theorem period_min {k t : ℕ} {p : Point} (hk : k % 4 ≠ 0)
    (ht : 0 < t) (hr : reset k p t) : period k ≤ t := by
  have h4 := (walk_heading k p t).symm
  rw [hr.1] at h4
  change t % 4 = 0 at h4
  rw [period_eq_lcm hk]
  exact Nat.le_of_dvd ht (Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero hr.2)
    (Nat.dvd_of_mod_eq_zero h4))

theorem fullWalk_one (p : Point) (m : ℕ) :
    fullWalk (3 * m + 1) p = walk (4 * m + 1) p (4 * (4 * m + 1)) := by
  have hk : order (3 * m + 1) = 4 * m + 1 := by unfold order; omega
  rw [fullWalk, hk, period, if_neg (by omega)]

theorem fullWalk_two (p : Point) (m : ℕ) :
    fullWalk (3 * m + 2) p = walk (4 * m + 2) p (2 * (4 * m + 2)) := by
  have hk : order (3 * m + 2) = 4 * m + 2 := by unfold order; omega
  rw [fullWalk, hk, period, if_pos (by omega)]

theorem fullWalk_three (p : Point) (m : ℕ) :
    fullWalk (3 * m + 3) p = walk (4 * m + 3) p (4 * (4 * m + 3)) := by
  have hk : order (3 * m + 3) = 4 * m + 3 := by unfold order; omega
  rw [fullWalk, hk, period, if_neg (by omega)]

/-! ## Block concatenation and signed ray sums -/

/-- One increasing sequence of lengths, from an arbitrary pose. -/
def block (p : Point) (f : Pose) : ℕ → State
  | 0 => (f, 0)
  | i + 1 => step p (↑i + 1) (block p f i)

/-- A prefix of a new block starts with length one, with exactly the old
crossing sum carried over. -/
theorem walk_block (k j : ℕ) (p : Point) {f : Pose}
    (hf : (walk k p (j * k)).1 = f) (i : ℕ) (hi : i ≤ k) :
    walk k p (j * k + i) =
      ((block p f i).1, (walk k p (j * k)).2 + (block p f i).2) := by
  induction i with
  | zero => simp [block, ← hf]
  | succ i ih =>
    have hmod : (j * k + i) % k = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    rw [← Nat.add_assoc, walk, hmod, ih (by omega), block]
    simp only [step, add_assoc]

/-- A block ends at `f`. The excess over the auxiliary ray sum `z` is
nonnegative, and it is positive precisely on `covered`. -/
structure Report (s : State) (f : Pose) (z : ℤ) (covered : Prop) : Prop where
  finish : s.1 = f
  lower : z ≤ s.2
  extra : z < s.2 ↔ covered

theorem Report.append {k j : ℕ} {p : Point} {f g : Pose} {z w : ℤ} {U V : Prop}
    (a : Report (walk k p (j * k)) f z U) (b : Report (block p f k) g w V) :
    Report (walk k p ((j + 1) * k)) g (z + w) (U ∨ V) := by
  rw [Nat.succ_mul, walk_block k j p a.finish k le_rfl]
  refine ⟨b.finish, add_le_add a.lower b.lower, ?_⟩
  rw [← a.extra, ← b.extra]
  have ha := a.lower
  have hb := b.lower
  dsimp only
  omega

theorem initial (k : ℕ) (p : Point) : Report (walk k p (0 * k)) start 0 False := by
  simp only [Nat.zero_mul, walk]
  exact ⟨rfl, le_rfl, by simp⟩

/-- Cell indices expressed in the coordinates with origin and first axis given by `f`.
The index of the negative of a half-integer with index `i` is `-i-1`. -/
def localCell (f : Pose) (p : Point) : Point :=
  let x := p.1 - f.pos.1
  let y := p.2 - f.pos.2
  match f.dir with
  | east  => (x, y)
  | north => (y, -x - 1)
  | west  => (-x - 1, -y - 1)
  | south => (-y - 1, x)

/-- Centers strictly between the vertical and horizontal boundary lines. -/
def inside (p : Point) (a b c d : ℤ) : Prop :=
  a ≤ p.1 ∧ p.1 < b ∧ c ≤ p.2 ∧ p.2 < d

instance (p : Point) (a b c d : ℤ) : Decidable (inside p a b c d) := by
  unfold inside
  infer_instance

def hit (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

/-- Potential whose difference along a vertical segment gives its ray sum. -/
def above (p : Point) (x y : ℤ) : ℤ := if p.1 < x ∧ p.2 < y then 1 else 0

theorem ray_horizontal (p : Point) (x x' y : ℤ) : ray p (x, y) (x', y) = 0 := by
  simp only [ray]
  split_ifs <;> omega

theorem ray_vertical (p : Point) (x a b : ℤ) :
    ray p (x, a) (x, b) = above p x b - above p x a := by
  simp only [ray, above, true_and, eq_self_iff_true]
  split_ifs <;> omega

theorem rect_ray (p : Point) (a b c d : ℤ) (hx : a ≤ b) (hy : c ≤ d) :
    above p b d - above p b c - (above p a d - above p a c) =
      hit (inside p a b c d) := by
  unfold above hit inside
  split_ifs <;> omega

/-- The auxiliary path takes two sides of a counterclockwise rectangle. -/
def bend (f : Pose) (u v : ℤ) := (f.advance u).advance v

def bendRay (p : Point) (f : Pose) (u v : ℤ) :=
  ray p f.pos (f.advance u).pos + ray p (f.advance u).pos (bend f u v).pos

theorem turn_four (f : Pose) : f.turn.turn.turn.turn = f := by
  obtain ⟨o, d⟩ := f
  cases d <;> rfl

theorem bend_next (f : Pose) (u v w : ℤ) :
    (bend f u v).advance (u + w) = bend f.turn v w := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  cases d <;> simp [bend, Pose.advance, Pose.turn, Dir.left] <;> omega

/-- Replacing the old bend and the next edge by the new bend leaves exactly
one counterclockwise rectangle. This works in all four orientations, also
when one of the sides is zero. -/
theorem bend_ray_next (p : Point) (f : Pose) (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    bendRay p f u v + ray p (bend f u v).pos (bend f.turn v w).pos =
      bendRay p f.turn v w + hit (inside (localCell f p) 0 u 0 v) := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  cases d <;> simp only [bendRay, bend, Pose.advance, Pose.turn, Dir.left,
    localCell, ray_horizontal, ray_vertical]
  · have h := rect_ray p x (x + u) y (y + v) (by omega) (by omega)
    unfold hit inside at h ⊢
    split_ifs at * <;> omega
  · have h := rect_ray p (x - v) x y (y + u) (by omega) (by omega)
    unfold hit inside at h ⊢
    split_ifs at * <;> omega
  · have h := rect_ray p (x - u) x (y - v) y (by omega) (by omega)
    unfold hit inside at h ⊢
    split_ifs at * <;> omega
  · have h := rect_ray p x (x + v) (y - u) y (by omega) (by omega)
    unfold hit inside at h ⊢
    split_ifs at * <;> omega

/-- One actual step has length `i+1 = u+w`. It traverses the old width
`u` in reverse and continues another `w` units along the same line. -/
theorem Report.next {p : Point} {f g : Pose} {i : ℕ} {u v : ℤ} {U : Prop}
    (h : Report (block p g i) (bend f u v) (bendRay p f u v) U)
    (w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : (i : ℤ) + 1 = u + w) :
    Report (block p g (i + 1)) (bend f.turn v w) (bendRay p f.turn v w)
      (U ∨ inside (localCell f p) 0 u 0 v) := by
  have hsum := bend_ray_next p f u v w hu hv
  have hlow := h.lower
  rw [block, hl]
  simp only [step, h.finish, bend_next]
  refine ⟨rfl, ?_, ?_⟩
  · unfold hit at hsum
    split at hsum <;> omega
  · rw [← h.extra]
    unfold hit at hsum
    split at hsum
    · rename_i hbox
      exact iff_of_true (by omega) (Or.inr hbox)
    · rename_i hbox
      rw [or_iff_left hbox]
      omega

theorem Report.relabel {s : State} {f : Pose} {z : ℤ} {U V : Prop}
    (h : Report s f z U) (he : U ↔ V) : Report s f z V :=
  ⟨h.finish, h.lower, h.extra.trans he⟩

theorem local_turn (f : Pose) (p : Point) :
    localCell f.turn p = ((localCell f p).2, -(localCell f p).1 - 1) := by
  obtain ⟨⟨x, y⟩, d⟩ := f
  cases d <;> simp [localCell, Pose.turn, Dir.left]

/-! ## A whole block

For `k = 4m+r` put `b = 2m`. The predicate `regionᵣ` describes where the
crossings in excess of the last bend are positive. In coordinates relative
to the starting pose, the three regions share a common left strip.
The rectangles on the right are nested within each of the two right quadrants.
We keep their exact union, even in the first round where some intervals are empty.
-/

def strip (b : ℤ) (p : Point) : Prop := inside p (-b) 0 (-b) b

def region₁ (b : ℤ) (p : Point) : Prop :=
  strip b p ∨ inside p 0 (b - 1) (2 - b) b

def region₂ (b : ℤ) (p : Point) : Prop :=
  strip b p ∨ inside p 0 (b + 1) (-b) 0 ∨ inside p 0 (b - 1) 0 b

def region₃ (b : ℤ) (p : Point) : Prop :=
  strip b p ∨ inside p 0 (b + 1) (-b) (b + 2)

theorem first_step (p : Point) (f : Pose) :
    Report (block p f 1) (bend f.turn.turn.turn 0 1)
      (bendRay p f.turn.turn.turn 0 1) (region₁ 0 (localCell f p)) := by
  have empty : ¬region₁ 0 (localCell f p) := by
    unfold region₁ strip inside
    omega
  rw [show region₁ 0 (localCell f p) = False from eq_false empty]
  obtain ⟨⟨x, y⟩, d⟩ := f
  cases d <;> constructor <;>
    simp [block, step, bend, bendRay, Pose.advance, Pose.turn, Dir.left, ray_horizontal]

/-- At step `4m+1` the two auxiliary sides point south and east.
The endpoint in local coordinates is `(2m+1, -2m)`. -/
theorem block_one (p : Point) (f : Pose) (m : ℕ) :
    Report (block p f (4 * m + 1)) (bend f.turn.turn.turn (2 * m) (2 * m + 1))
      (bendRay p f.turn.turn.turn (2 * m) (2 * m + 1)) (region₁ (2 * m) (localCell f p)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add]
    exact first_step p f
  | succ m ih =>
    have a := ih.next (2 * m + 2) (by omega) (by omega) (by omega)
    rw [turn_four] at a
    have b := a.next (2 * m + 2) (by omega) (by omega) (by omega)
    have c := b.next (2 * m + 2) (by omega) (by omega) (by omega)
    have d := c.next (2 * m + 2 + 1) (by omega) (by omega) (by omega)
    rw [show 4 * (m + 1) + 1 = 4 * m + 1 + 1 + 1 + 1 + 1 by omega,
      show 2 * (↑(m + 1 : ℕ) : ℤ) = 2 * m + 2 by omega]
    apply d.relabel
    simp only [local_turn, region₁, strip, inside]
    omega

/-- The auxiliary sides now point east and north. -/
theorem block_two (p : Point) (f : Pose) (m : ℕ) :
    Report (block p f (4 * m + 2)) (bend f (2 * m + 1) (2 * m + 2))
      (bendRay p f (2 * m + 1) (2 * m + 2)) (region₂ (2 * m) (localCell f p)) := by
  have a := (block_one p f m).next (2 * m + 2) (by omega) (by omega) (by omega)
  rw [turn_four] at a
  apply a.relabel
  simp only [local_turn, region₁, region₂, strip, inside]
  omega

/-- The auxiliary sides now point north and west. -/
theorem block_three (p : Point) (f : Pose) (m : ℕ) :
    Report (block p f (4 * m + 3)) (bend f.turn (2 * m + 2) (2 * m + 2))
      (bendRay p f.turn (2 * m + 2) (2 * m + 2)) (region₃ (2 * m) (localCell f p)) := by
  apply ((block_two p f m).next (2 * m + 2) (by omega) (by omega) (by omega)).relabel
  unfold region₂ region₃ strip inside
  omega

/-! ## Disjoint descriptions of the support

All bounds are in the original coordinate system. In the third case we cut
the rotated union into five vertical strips. The two cuts on each side of
the center have distances `b` and `b+1` from the vertical axis.
-/

def rect (a b c d : ℤ) : Finset Point :=
  (Finset.Ico a b) ×ˢ (Finset.Ico c d)

theorem mem_rect (p : Point) (a b c d : ℤ) :
    p ∈ rect a b c d ↔ inside p a b c d := by
  simp only [rect, Finset.mem_product, Finset.mem_Ico, inside, and_assoc]

/-- Central square with four exterior strips. -/
def tiles₁ (b : ℤ) : Finset Point :=
  rect 0 (2 * b + 1) (-b) (b + 1) ∪
  rect (-b) 0 (-b) b ∪
  rect 1 (2 * b + 1) (-2 * b) (-b) ∪
  rect (2 * b + 1) (3 * b + 1) (1 - b) (b + 1) ∪
  rect 0 (2 * b) (b + 1) (2 * b + 1)

/-- The central rectangle and its top and bottom extensions form one column. -/
def tiles₂ (b : ℤ) : Finset Point :=
  rect (-b) 0 (-b) b ∪
  rect 0 (b + 1) (-b) (2 * b + 2) ∪
  rect (b + 1) (2 * b + 1) 2 (2 * b + 2)

/-- Five columns of the four copies rotated about `(0, b+2)`. -/
def tiles₃ (b : ℤ) : Finset Point :=
  rect (-2 * b - 2) (-b - 1) 1 (2 * b + 2) ∪
  rect (-b - 1) (-b) 1 (3 * b + 4) ∪
  rect (-b) b (-b) (3 * b + 4) ∪
  rect b (b + 1) (-b) (2 * b + 3) ∪
  rect (b + 1) (2 * b + 2) 2 (2 * b + 3)

theorem rect_card (a b c d : ℤ) (hx : a ≤ b) (hy : c ≤ d) :
    ((rect a b c d).card : ℤ) = (b - a) * (d - c) := by
  rw [rect, Finset.card_product, Nat.cast_mul, Int.card_Ico_of_le a b hx,
    Int.card_Ico_of_le c d hy]

-- Each use produces both the disjointness proofs and the side-length bounds.
local macro "count_rectangles" : tactic => `(tactic| (
  apply Int.natCast_inj.mp
  repeat rw [Finset.card_union_of_disjoint]
  · push_cast
    simp (disch := omega) only [rect_card]
    ring
  all_goals
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [Finset.mem_union, mem_rect, inside] at hp hq
    omega))

theorem tiles_one_card (m : ℕ) : (tiles₁ (2 * m)).card = 48 * m^2 + 8 * m + 1 := by
  unfold tiles₁
  count_rectangles

theorem tiles_two_card (m : ℕ) : (tiles₂ (2 * m)).card = 28 * m^2 + 10 * m + 2 := by
  unfold tiles₂
  count_rectangles

theorem tiles_three_card (m : ℕ) : (tiles₃ (2 * m)).card = 48 * m^2 + 40 * m + 8 := by
  unfold tiles₃
  count_rectangles

theorem cover_one (p : Point) (b : ℤ) :
    (inside p 0 (2 * b + 1) (-b) (b + 1) ∨
      region₁ b (localCell start p) ∨
      region₁ b (localCell ⟨(b + 1, -b), north⟩ p) ∨
      region₁ b (localCell ⟨(2 * b + 1, 1), west⟩ p) ∨
      region₁ b (localCell ⟨(b, b + 1), south⟩ p)) ↔
    p ∈ tiles₁ b := by
  simp only [tiles₁, Finset.mem_union, mem_rect, region₁, strip, inside, start, localCell,
    or_assoc]
  constructor
  · -- The right part of every rotated block lies in the central square.
    rintro (h | h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · right; left; omega
    · left; omega
    · right; right; left; omega
    · left; omega
    · right; right; right; left; omega
    · left; omega
    · right; right; right; right; omega
    · left; omega
  · rintro (h | h | h | h | h)
    · exact Or.inl h
    · right; left; omega
    · iterate 3 right
      left; omega
    · iterate 5 right
      left; omega
    · iterate 7 right
      left; omega

theorem cover_two (p : Point) (b : ℤ) (hb : 0 ≤ b) :
    (inside p 0 (b + 1) 0 (b + 2) ∨
      region₂ b (localCell start p) ∨
      region₂ b (localCell ⟨(b + 1, b + 2), west⟩ p)) ↔
    p ∈ tiles₂ b := by
  simp only [tiles₂, Finset.mem_union, mem_rect, region₂, strip, inside, start, localCell]
  omega

theorem cover_three (p : Point) (b : ℤ) (hb : 0 ≤ b) :
    (region₃ b (localCell start p) ∨
      region₃ b (localCell ⟨(-(b + 2), b + 2), south⟩ p) ∨
      region₃ b (localCell ⟨(0, 2 * b + 4), west⟩ p) ∨
      region₃ b (localCell ⟨(b + 2, b + 2), north⟩ p)) ↔
    p ∈ tiles₃ b := by
  simp only [tiles₃, Finset.mem_union, mem_rect, region₃, strip, inside, start, localCell,
    or_assoc]
  constructor
  · rintro (h | h | h | h | h | h | h | h) <;> omega
  · rintro (h | h | h | h | h) <;> omega

/-! ## Joining the blocks

The `finish` component verifies the pose at every join. The remaining auxiliary
crossings give a square, a rectangle, and zero, respectively. -/

theorem Report.close {s : State} {f : Pose} {z : ℤ} {U : Prop}
    (h : Report s f z U) (C : Prop) [Decidable C] (hz : z = hit C) :
    Report s f 0 (C ∨ U) := by
  have hl := h.lower
  unfold hit at hz
  refine ⟨h.finish, ?_, ?_⟩
  · split at hz <;> omega
  · rw [← h.extra]
    by_cases hc : C
    · rw [if_pos hc] at hz
      exact iff_of_true (by omega) (Or.inl hc)
    · rw [if_neg hc] at hz
      rw [or_iff_right hc, hz]

theorem cycle_one (m : ℕ) (p : Point) :
    Report (fullWalk (3 * m + 1) p) start 0 (p ∈ tiles₁ (2 * m)) := by
  rw [fullWalk_one]
  let b : ℤ := 2 * m
  let f₁ : Pose := ⟨(b + 1, -b), north⟩
  let f₂ : Pose := ⟨(2 * b + 1, 1), west⟩
  let f₃ : Pose := ⟨(b, b + 1), south⟩
  have part₁ := (initial (4 * m + 1) p).append (block_one p start m)
  have end₁ : bend start.turn.turn.turn b (b + 1) = f₁ := by
    simp [bend, start, Pose.turn, Pose.advance, Dir.left, f₁]
  rw [end₁] at part₁
  have part₂ := part₁.append (block_one p f₁ m)
  have end₂ : bend f₁.turn.turn.turn b (b + 1) = f₂ := by
    simp [bend, Pose.turn, Pose.advance, Dir.left, f₁, f₂]
    omega
  rw [end₂] at part₂
  have part₃ := part₂.append (block_one p f₂ m)
  have end₃ : bend f₂.turn.turn.turn b (b + 1) = f₃ := by
    simp [bend, Pose.turn, Pose.advance, Dir.left, f₂, f₃]
    omega
  rw [end₃] at part₃
  have part₄ := part₃.append (block_one p f₃ m)
  have end₄ : bend f₃.turn.turn.turn b (b + 1) = start := by
    simp [bend, start, Pose.turn, Pose.advance, Dir.left, f₃]
  rw [end₄] at part₄
  have closed := part₄.close (inside p 0 (2 * b + 1) (-b) (b + 1)) (by
    rw [← rect_ray p 0 (2 * b + 1) (-b) (b + 1) (by omega) (by omega)]
    simp only [b, f₁, f₂, f₃, start, bendRay, bend, Pose.turn, Pose.advance,
      Dir.left, ray_horizontal, ray_vertical]
    ring_nf)
  apply closed.relabel
  simp only [false_or, or_assoc]
  exact cover_one p b

theorem cycle_two (m : ℕ) (p : Point) :
    Report (fullWalk (3 * m + 2) p) start 0 (p ∈ tiles₂ (2 * m)) := by
  rw [fullWalk_two]
  let b : ℤ := 2 * m
  let f₁ : Pose := ⟨(b + 1, b + 2), west⟩
  have part₁ := (initial (4 * m + 2) p).append (block_two p start m)
  have end₁ : bend start (b + 1) (b + 2) = f₁ := by
    simp [bend, start, Pose.advance, Dir.left, f₁]
  rw [end₁] at part₁
  have part₂ := part₁.append (block_two p f₁ m)
  have end₂ : bend f₁ (b + 1) (b + 2) = start := by
    simp [bend, start, Pose.advance, Dir.left, f₁]
  rw [end₂] at part₂
  have closed := part₂.close (inside p 0 (b + 1) 0 (b + 2)) (by
    rw [← rect_ray p 0 (b + 1) 0 (b + 2) (by omega) (by omega)]
    simp only [b, f₁, start, bendRay, bend, Pose.advance, Dir.left,
      ray_horizontal, ray_vertical]
    ring_nf)
  apply closed.relabel
  simp only [false_or, or_assoc]
  exact cover_two p b (by omega)

theorem cycle_three (m : ℕ) (p : Point) :
    Report (fullWalk (3 * m + 3) p) start 0 (p ∈ tiles₃ (2 * m)) := by
  rw [fullWalk_three]
  let b : ℤ := 2 * m
  let f₁ : Pose := ⟨(-(b + 2), b + 2), south⟩
  let f₂ : Pose := ⟨(0, 2 * b + 4), west⟩
  let f₃ : Pose := ⟨(b + 2, b + 2), north⟩
  have part₁ := (initial (4 * m + 3) p).append (block_three p start m)
  have end₁ : bend start.turn (b + 2) (b + 2) = f₁ := by
    simp [bend, start, Pose.turn, Pose.advance, Dir.left, f₁]
  rw [end₁] at part₁
  have part₂ := part₁.append (block_three p f₁ m)
  have end₂ : bend f₁.turn (b + 2) (b + 2) = f₂ := by
    simp [bend, Pose.turn, Pose.advance, Dir.left, f₁, f₂]
    omega
  rw [end₂] at part₂
  have part₃ := part₂.append (block_three p f₂ m)
  have end₃ : bend f₂.turn (b + 2) (b + 2) = f₃ := by
    simp [bend, Pose.turn, Pose.advance, Dir.left, f₂, f₃]
    omega
  rw [end₃] at part₃
  have part₄ := part₃.append (block_three p f₃ m)
  have end₄ : bend f₃.turn (b + 2) (b + 2) = start := by
    simp [bend, start, Pose.turn, Pose.advance, Dir.left, f₃]
  rw [end₄] at part₄
  have closed := part₄.close False (by
    simp only [b, f₁, f₂, f₃, start, bendRay, bend, Pose.turn, Pose.advance,
      Dir.left, ray_horizontal, ray_vertical, hit, if_false]
    ring_nf)
  apply closed.relabel
  simp only [false_or, or_assoc]
  exact cover_three p b (by omega)

/-! ## Closure, the full support and its cardinality -/

theorem cycle_zero (p : Point) :
    Report (fullWalk 0 p) start 0 (p ∈ (∅ : Finset Point)) := by
  change Report (start, 0) start 0 _
  exact ⟨rfl, le_rfl, by simp⟩

theorem cycle_exists (n : ℕ) :
    ∃ s : Finset Point, ∀ p, Report (fullWalk n p) start 0 (p ∈ s) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨∅, cycle_zero⟩
  obtain ⟨m, rfl | rfl | rfl⟩ := index_cases n (by omega)
  · exact ⟨_, cycle_one m⟩
  · exact ⟨_, cycle_two m⟩
  · exact ⟨_, cycle_three m⟩

/-- For every positive index the chosen endpoint passes the original stopping
test within the prescribed bound, and no earlier positive time passes it. -/
theorem first_return (n : ℕ) (hn : 0 < n) (p : Point) :
    let k := order n
    0 < period k ∧ period k ≤ 4 * k ∧ reset k p (period k) ∧
      ∀ t, 0 < t → reset k p t → period k ≤ t := by
  have hk : order n % 4 ≠ 0 := (order_enumerates.2 _).mp ⟨n, hn, rfl⟩
  obtain ⟨s, h⟩ := cycle_exists n
  refine ⟨?_, ?_, ⟨(h p).finish, ?_⟩, fun _ ht hr => period_min hk ht hr⟩
  · unfold period
    split <;> omega
  · unfold period
    split <;> omega
  · unfold period
    split <;> simp

theorem winding_nonneg (n : ℕ) (p : Point) : 0 ≤ winding n p := by
  obtain ⟨s, h⟩ := cycle_exists n
  exact (h p).lower

/-- All integer-indexed cells with nonzero signed winding, with no bounding box. -/
def support (n : ℕ) : Set Point := {p | winding n p ≠ 0}

theorem support_eq {n : ℕ} {s : Finset Point}
    (h : ∀ p, Report (fullWalk n p) start 0 (p ∈ s)) :
    support n = (s : Set Point) := by
  ext p
  change winding n p ≠ 0 ↔ p ∈ s
  have hp : 0 < winding n p ↔ p ∈ s := (h p).extra
  rw [← hp]
  have hn : 0 ≤ winding n p := (h p).lower
  omega

theorem support_finite (n : ℕ) : (support n).Finite := by
  obtain ⟨s, h⟩ := cycle_exists n
  rw [support_eq h]
  exact s.finite_toSet

/-- Count each cell of the full support exactly once. -/
noncomputable def count (n : ℕ) : ℕ := (support_finite n).toFinset.card

theorem count_eq {n : ℕ} {s : Finset Point}
    (h : ∀ p, Report (fullWalk n p) start 0 (p ∈ s)) : count n = s.card := by
  unfold count
  congr 1
  ext p
  rw [Set.Finite.mem_toFinset, support_eq h]
  rfl

theorem count_zero : count 0 = 0 :=
  (count_eq cycle_zero).trans Finset.card_empty

theorem count_one (m : ℕ) : count (3 * m + 1) = 48 * m^2 + 8 * m + 1 :=
  (count_eq (cycle_one m)).trans (tiles_one_card m)

theorem count_two (m : ℕ) : count (3 * m + 2) = 28 * m^2 + 10 * m + 2 :=
  (count_eq (cycle_two m)).trans (tiles_two_card m)

theorem count_three (m : ℕ) : count (3 * m + 3) = 48 * m^2 + 40 * m + 8 :=
  (count_eq (cycle_three m)).trans (tiles_three_card m)

/-! ## The two conjectures in the original sequence index -/

/-- The piecewise formula of OEIS A402918. Index zero is the constant
coefficient of the generating function. -/
theorem area_formula (n : ℕ) :
    (count n : ℚ) =
      if n = 0 then 0
      else if n % 3 = 1 then (16 * (n : ℚ)^2 - 24 * n + 11) / 3
      else if n % 3 = 2 then (28 * (n : ℚ)^2 - 82 * n + 70) / 9
      else (16 * (n : ℚ)^2 - 56 * n + 48) / 3 := by
  by_cases hn : n = 0
  · simp [hn, count_zero]
  obtain ⟨m, rfl | rfl | rfl⟩ := index_cases n (Nat.pos_of_ne_zero hn)
  · rw [count_one, if_neg hn, if_pos (by omega)]
    push_cast
    ring
  · rw [count_two, if_neg hn, if_neg (by omega), if_pos (by omega)]
    push_cast
    ring
  · rw [count_three, if_neg hn, if_neg (by omega), if_neg (by omega)]
    push_cast
    ring

/-- Each quadratic has zero third difference with stride three at positive indices. -/
theorem third_difference (n : ℕ) (hn : 0 < n) :
    (count (n + 9) : ℚ) - 3 * count (n + 6) + 3 * count (n + 3) - count n = 0 := by
  simp (disch := omega) only [area_formula, if_neg,
    show (n + 9) % 3 = n % 3 by omega, show (n + 6) % 3 = n % 3 by omega,
    show (n + 3) % 3 = n % 3 by omega]
  push_cast
  split_ifs <;> ring

open PowerSeries

private theorem coeff_third_difference (F : PowerSeries ℚ) (n : ℕ) :
    coeff ℚ n (F * (1 - X^3)^3) = coeff ℚ n F
      - 3 * (if 3 ≤ n then coeff ℚ (n - 3) F else 0)
      + 3 * (if 6 ≤ n then coeff ℚ (n - 6) F else 0)
      - (if 9 ≤ n then coeff ℚ (n - 9) F else 0) := by
  rw [show F * (1 - X^3)^3 =
      F - C ℚ 3 * (F * X^3) + C ℚ 3 * (F * X^6) - F * X^9 by
        rw [map_ofNat]
        ring]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow']

set_option maxHeartbeats 1200000 in
/-- The ordinary generating function in ℚ⟦X⟧. Its denominator has
constant term one, so the inverse is defined in the power series ring. -/
theorem generating_function :
    PowerSeries.mk (fun n => (count n : ℚ)) =
      X * (1 + 2 * X + 8 * X^2 + 54 * X^3 + 34 * X^4 + 72 * X^5 + 41 * X^6 + 20 * X^7 + 16 * X^8) *
      ((1 - X^3)^3)⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq (by simp)).mpr
  rw [show (X * (1 + 2 * X + 8 * X^2 + 54 * X^3 + 34 * X^4 + 72 * X^5 + 41 * X^6 +
      20 * X^7 + 16 * X^8) : PowerSeries ℚ) =
      X + C ℚ 2 * X^2 + C ℚ 8 * X^3 + C ℚ 54 * X^4 + C ℚ 34 * X^5 +
      C ℚ 72 * X^6 + C ℚ 41 * X^7 + C ℚ 20 * X^8 + C ℚ 16 * X^9 by
        simp only [map_ofNat]
        ring]
  apply PowerSeries.ext
  intro n
  simp only [coeff_third_difference, coeff_mk, map_add, coeff_X, coeff_C_mul_X_pow]
  -- Check the numerator up to degree nine. All later coefficients vanish.
  by_cases h : n ≤ 9
  · interval_cases n <;> norm_num [area_formula]
  · simp (disch := omega) only [if_pos, if_neg, add_zero]
    rw [show n - 3 = n - 9 + 6 by omega, show n - 6 = n - 9 + 3 by omega]
    nth_rw 1 [show n = n - 9 + 9 by omega]
    exact third_difference (n - 9) (by omega)

#print axioms order_enumerates
#print axioms bend_ray_next
#print axioms period_eq_lcm
#print axioms first_return
#print axioms winding_nonneg
#print axioms support_finite
#print axioms count_zero
#print axioms count_one
#print axioms count_two
#print axioms count_three
#print axioms area_formula
#print axioms generating_function

end A402918
