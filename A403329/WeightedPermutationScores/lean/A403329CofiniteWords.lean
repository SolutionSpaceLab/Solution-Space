import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving labels, adapted from Hudi He's MIT-licensed A403329Coverage
(Copyright (c) 2026 Hudi He). We use the five-label alphabet only. -/
namespace A403329Cofinite.C
abbrev State := List ℤ
abbrev Cell := ℤ × ℤ
abbrev Weights := ℕ → ℤ
abbrev Table := State → List Cell → Prop

def standard : State := [0,1,2,3,4]
def run (b : ℤ) (n : ℕ) := (List.range n).map fun i : ℕ => b + (i:ℤ)
def labels (s : State) (k : ℕ) := s ++ run 5 (k-5)
def raw (w : Weights) : List ℤ → ℤ
  | [] => 0
  | a :: xs => a * w xs.length + raw w xs
def loss (w : Weights) (xs : List ℤ) := raw w xs - raw w (run 0 xs.length)
def Hits (w : Weights) (k : ℕ) (s : State) (d : ℤ) :=
  ∃ xs, xs.Perm (labels s k) ∧ loss w xs = d

def Edge (s : State) (a : ℤ) (t : State) : Prop :=
  t.length = 5 ∧ (a :: t.map (· + 1)).Perm (s ++ [5])
def Inside (c : Cell) (z y : ℤ) := c.1 * y ≤ z ∧ z ≤ c.2 * y
def Covers (w : Weights) (k : ℕ) (s : State) (cells : List Cell) :=
  ∀ c ∈ cells, ∀ d, Inside c (32*(d-8)) (w (k-1)) → Hits w k s d
def Valid (tab : Table) (w : Weights) (k : ℕ) :=
  ∀ s cells, tab s cells → Covers w k s cells

def Initial (w : Weights) := ∀ i : ℕ, i < 8 → w i = 2^i
def Tail (w : Weights) := ∀ i : ℕ, 7 ≤ i →
  3*w i ≤ 2*w (i+1) ∧ 5*w (i+1) ≤ 11*w i

theorem run_step (b : ℤ) (t : ℕ) :
    run b (t + 1) = b :: (run b t).map (· + 1) := by
  simp [run, List.range_succ_eq_map, Function.comp_def, add_assoc]

theorem labels_standard (k : ℕ) (hk : 5 ≤ k) : labels standard k = run 0 k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [labels, Nat.add_sub_cancel_left, run, List.range_add,
    List.map_append, List.map_map, Function.comp_def, Nat.cast_add, Nat.cast_ofNat, zero_add]
  rfl

theorem raw_add (w : Weights) (xs : List ℤ) :
    raw w (xs.map (· + 1)) = raw w xs + raw w (List.replicate xs.length 1) := by
  induction xs with
  | nil => simp [raw]
  | cons a xs ih =>
    rw [List.map_cons, raw, List.length_cons, List.replicate_succ, raw, raw,
      List.length_replicate, List.length_map, ih]
    ring

theorem prepend {s t : State} {a d : ℤ} {k : ℕ} {w : Weights}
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
    rw [show k+1-5 = k-5+1 by omega, run_step, List.map_append]
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using
      edge.2.append_right ((run 5 (k-5)).map (· + 1))
  · rw [loss, List.length_cons, List.length_map, hlen, run_step, raw, raw, raw_add, raw_add,
      List.length_map, hlen, show (run 0 k).length = k by simp [run]]
    rw [loss, hlen] at hx
    linarith

/-- Shift all eight labels by five to make a natural-number bit index. -/
def label (i : ℕ) : ℤ := (i : ℤ) - 5
def code : List ℕ → ℕ
  | [] => 0
  | a :: xs => a * 2^xs.length + code xs

theorem code_raw {w : Weights} (hw : Initial w) (xs : List ℕ) (h : xs.length ≤ 8) :
    raw w (xs.map label) = (code xs : ℤ) - 5*((2:ℤ)^xs.length - 1) := by
  induction xs with
  | nil => simp [code,raw]
  | cons a xs ih =>
    rw [List.length_cons] at h
    rw [List.map_cons, raw, List.length_map, hw _ (by omega), ih (by omega),
      code, List.length_cons, pow_succ, label]
    push_cast
    ring

theorem baseline {w : Weights} (hw : Initial w) : raw w (run 0 8) = 247 := by
  change raw w [0,1,2,3,4,5,6,7] = 247
  simp only [raw, List.length_cons, List.length_nil]
  norm_num [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide),
    hw 4 (by decide), hw 5 (by decide), hw 6 (by decide), hw 7 (by decide)]

/-- Bit i is backed by a concrete ordering with dyadic sum i. -/
def Sound (alphabet : List ℕ) (bits : ℕ) :=
  ∀ i, bits.testBit i = true → ∃ xs, xs.Perm alphabet ∧ code xs = i

theorem empty : Sound [] 1 := by
  intro i hi
  exact ⟨[],List.Perm.refl _,(Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi).symm⟩

theorem pick (left : List ℕ) (a : ℕ) (right : List ℕ) {bits : ℕ}
    (h : Sound (left ++ right) bits) :
    Sound (left ++ a :: right) (bits <<< (a * 2^(left ++ right).length)) := by
  intro i hi
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨xs,hp,hx⟩ := h _ hi.2
  refine ⟨a :: xs, (hp.cons a).trans List.perm_middle.symm, ?_⟩
  rw [code, hp.length_eq, hx, Nat.add_sub_of_le hi.1]

theorem join {s : List ℕ} {u v : ℕ} (h : Sound s u) (g : Sound s v) : Sound s (u ||| v) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (h i) (g i)

def seedCheck (bits : ℕ) (c : Cell) : Bool :=
  let start := 1530 + 4*c.1
  let mask := (1 <<< (4*(c.2-c.1)+1).toNat) - 1
  decide (0 ≤ start) && ((bits >>> start.toNat) &&& mask == mask)

theorem bit_in_range {bits : ℕ} {c : Cell} (h : seedCheck bits c = true)
    {d : ℤ} (hd : Inside c (32*(d-8)) 128) :
    ∃ i : ℕ, bits.testBit i = true ∧ (i:ℤ) = d + 1522 := by
  let start := 1530 + 4*c.1
  let k := (4*(c.2-c.1)+1).toNat
  let j := (d+1522-start).toNat
  simp only [seedCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold Inside at hd
  have hs : 0 ≤ start := h.1
  have hj : j < k := by unfold j k start; omega
  have e : ((bits >>> start.toNat) &&& ((1 <<< k)-1)) = (1 <<< k)-1 := h.2
  have t := congrArg (fun x : ℕ => x.testBit j) e
  simp [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one,
    hj] at t
  refine ⟨start.toNat+j, ?_, ?_⟩
  · simpa [Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, Nat.add_comm] using t
  · unfold j start at *
    omega

theorem seed {s : State} {cs : List Cell} {alph : List ℕ} {bits : ℕ}
    (ha : alph.map label = labels s 8) (hl : alph.length = 8)
    (hs : Sound alph bits) (hc : cs.all (seedCheck bits) = true)
    {w : Weights} (hw : Initial w) : Covers w 8 s cs := by
  intro c h d hd
  rw [show w (8-1) = 128 by rw [hw _ (by decide)]; decide] at hd
  obtain ⟨i,hi,he⟩ := bit_in_range (List.all_eq_true.mp hc c h) hd
  obtain ⟨xs,hp,eq⟩ := hs i hi
  have len := hp.length_eq.trans hl
  refine ⟨xs.map label, (hp.map label).trans (ha ▸ List.Perm.refl _), ?_⟩
  rw [loss, List.length_map, len, baseline hw, code_raw hw xs (by omega), eq, he, len]
  ring

end A403329Cofinite.C
