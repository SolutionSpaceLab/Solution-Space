/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Hudi He
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A403329. Stabilization and the first repeated permanent
Lean 4.19.0, Mathlib v4.19.0. All matrix and convolution indices start at zero.
The permanent is written out to make the convention (columns to rows) explicit.
A list x encodes the subdiagonal followed by the first row, with one subtracted
from each label. The rank counts distinct values, starting at one.

See `tail_theorem`, `boundary_theorem`, `sharp_threshold`, `fixed_rank`,
`sharp_ranks`, `two_witnesses`, `first_tie` and `sharp_eight`.
-/

namespace A403329
open Finset

/-! ## The permanent and its leading-block recurrence -/

def permanent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, M (σ i) i

private noncomputable def insertPerm {n : ℕ}
    (p : Fin (n+1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.cons (α := fun _ => Fin (n+1)) p.1
    (fun j => p.1.succAbove (p.2 j))) (by
      apply Finite.injective_iff_bijective.mp
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp
      · simp [Ne.symm (Fin.succAbove_ne _ _)]
      · simp [Fin.succAbove_ne]
      · simp [Fin.succAbove_right_injective.eq_iff])

theorem expandColumn {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    permanent M = ∑ i, M i 0 * permanent (M.submatrix i.succAbove Fin.succ) := by
  have hb : Function.Bijective (insertPerm (n := n)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨i,σ⟩ ⟨j,τ⟩ h
      have hij := DFunLike.congr_fun h 0
      simp [insertPerm] at hij
      subst j
      congr 1
      apply Equiv.ext
      intro x
      have hx := DFunLike.congr_fun h x.succ
      simpa [insertPerm, Fin.succAbove_right_injective.eq_iff] using hx
    · simp [Fintype.card_perm, Nat.factorial_succ]
  unfold permanent
  rw [← Equiv.sum_comp (Equiv.ofBijective _ hb), Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_succ]
  simp [insertPerm]

theorem permanent_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    permanent M.transpose = permanent M := by
  unfold permanent
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

theorem expandRow {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) :
    permanent M = ∑ i, M 0 i * permanent (M.submatrix Fin.succ i.succAbove) := by
  simpa only [permanent_transpose, ← Matrix.transpose_submatrix, Matrix.transpose_apply]
    using expandColumn M.transpose

/-- Upper Hessenberg Toeplitz matrix with subdiagonal b and first row a. -/
def H (b : ℤ) (a : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val ≤ j.val then a (j.val - i.val)
    else if i.val = j.val + 1 then b else 0

theorem minor (b : ℤ) (a : ℕ → ℤ) (n : ℕ) (i : Fin (n+1)) :
    permanent ((H b a (n+1)).submatrix Fin.succ i.succAbove) =
      b ^ i.val * permanent (H b a (n-i.val)) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    simp [permanent]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have hm : (H b a (n+2)).submatrix Fin.succ Fin.succ = H b a (n+1) := by
        ext x y
        simp [H]
      simp [hm]
    | succ j =>
      let B := (H b a (n+2)).submatrix Fin.succ j.succ.succAbove
      have hm : B.submatrix Fin.succ Fin.succ =
          (H b a (n+1)).submatrix Fin.succ j.succAbove := by
        ext x y
        simp [B, H, Fin.succ_succAbove_succ]
      change permanent B = _
      rw [expandColumn, sum_eq_single_of_mem 0 (mem_univ _)]
      · rw [Fin.succAbove_zero, hm, ih]
        have h00 : B 0 0 = b := by simp [B, H, Fin.succ_succAbove_zero]
        rw [show n+1-j.succ.val = n-j.val by simp]
        simp [h00, pow_succ', mul_assoc]
      · intro x _ hx
        have hx' : x.val ≠ 0 := fun he => hx (Fin.ext he)
        have hz : B x 0 = 0 := by simp [B, H, Fin.succ_succAbove_zero, hx']
        rw [hz, zero_mul]

abbrev Seq := ℕ → ℤ

def conv (f g : Seq) (n : ℕ) : ℤ :=
  ∑ i ∈ range (n+1), f i * g (n-i)

def tail (f : Seq) : Seq := fun i => f (i+1)

/-- The weighted leading-permanent recurrence, realized by a matrix with b = 1. -/
def P (u : Seq) (n : ℕ) := permanent (H 1 u n)

@[simp] theorem P_zero (u : Seq) : P u 0 = 1 := by simp [P, permanent]

theorem permanent_step (b : ℤ) (a : Seq) (n : ℕ) :
    permanent (H b a (n+1)) =
      ∑ i ∈ range (n+1), b^i * a i * permanent (H b a (n-i)) := by
  rw [expandRow, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [minor, show H b a (n+1) 0 i = a i.val by simp [H]]
  ring

theorem P_step (u : Seq) (n : ℕ) : P u (n+1) = conv u (P u) n := by
  simp [P, permanent_step, conv]

theorem permanent_eq_P (b : ℤ) (a : Seq) (n : ℕ) :
    permanent (H b a n) = P (fun i => b^i * a i) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [permanent]
    | succ n =>
      rw [permanent_step, P_step, conv]
      refine sum_congr rfl fun i _ => ?_
      rw [ih (n-i) (by omega)]

@[simp] theorem conv_zero (f g : Seq) : conv f g 0 = f 0 * g 0 := by simp [conv]

theorem conv_left (f g : Seq) (n : ℕ) :
    conv f g (n+1) = f 0 * g (n+1) + conv (tail f) g n := by
  unfold conv
  rw [sum_range_succ', add_comm]
  simp [tail]

theorem conv_right (f g : Seq) (n : ℕ) :
    conv f g (n+1) = conv f (tail g) n + f (n+1) * g 0 := by
  unfold conv
  rw [sum_range_succ, Nat.sub_self]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega]
  rfl

theorem conv_comm (f g : Seq) (n : ℕ) : conv f g n = conv g f n := by
  induction n generalizing f g with
  | zero => simp [mul_comm]
  | succ n ih => rw [conv_left, conv_right g, ih, add_comm, mul_comm]

theorem conv_assoc (f g h : Seq) (n : ℕ) :
    conv (conv f g) h n = conv f (conv g h) n := by
  induction n generalizing f with
  | zero => simp [mul_assoc]
  | succ n ih =>
    rw [conv_left, conv_left f (conv g h), conv_left g h, conv_zero, ← ih]
    have aux : conv (tail (conv f g)) h n =
        f 0 * conv (tail g) h n + conv (conv (tail f) g) h n := by
      unfold conv
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      change conv f g (i+1) * h (n-i) = _
      rw [conv_left]
      unfold conv tail
      ring
    rw [aux]
    ring

def v (i : ℕ) : ℤ := i + 2
def m := P v
def T (u : Seq) := conv (P u) m
def W := conv m m

@[simp] theorem m_zero : m 0 = 1 := P_zero v
theorem m_step (n : ℕ) : m (n+1) = conv v m n := P_step v n

/-- First comparison identity, valid without positivity or permutation assumptions. -/
theorem comparison (u : Seq) (n : ℕ) :
    P u (n+1) - m (n+1) = conv (fun i => u i - v i) (T u) n := by
  have hu : tail (P u) = conv u (P u) := funext (P_step u)
  have hv : tail m = conv v m := funext m_step
  have he := (conv_left (P u) m n).symm.trans (conv_right (P u) m n)
  rw [P_zero, m_zero, hu, hv, conv_assoc, conv_comm (P u) (conv v m),
    conv_assoc, show conv m (P u) = conv (P u) m from funext (conv_comm _ _)] at he
  have hs : conv (fun i => u i - v i) (T u) n =
      conv u (T u) n - conv v (T u) n := by simp [conv, sub_mul, sum_sub_distrib]
  rw [hs]
  unfold T
  linarith

/-!
## Comparison by prefix sums, growth of the weights
`diff` uses zero at the missing index −1. All subtractions of values are in ℤ.
-/

def prev (f : Seq) : Seq
  | 0 => 0
  | n+1 => f n

def diff (f : Seq) : Seq := fun i => f i - prev f i
def partialSum (f : Seq) (i : ℕ) := ∑ j ∈ range (i+1), f j
def S (u : Seq) := partialSum (fun i => u i - v i)
def Δ := diff W

@[simp] theorem diff_zero (f : Seq) : diff f 0 = f 0 := by simp [diff, prev]
theorem diff_succ (f : Seq) (n : ℕ) : diff f (n+1) = f (n+1) - f n := rfl

theorem diff_conv (f g : Seq) : diff (conv f g) = conv f (diff g) := by
  funext n
  have ha : conv f (prev g) n = prev (conv f g) n := by
    cases n with
    | zero => simp [prev]
    | succ n => rw [conv_right]; simp [prev, show tail (prev g) = g by rfl]
  change conv f g n - prev (conv f g) n = _
  rw [← ha]
  simp only [diff, conv, mul_sub, sum_sub_distrib]

theorem by_parts (f g : Seq) (n : ℕ) :
    conv f g n = conv (partialSum f) (diff g) n := by
  have h : diff (partialSum f) = f := by
    funext i
    cases i with
    | zero => simp [partialSum]
    | succ i => rw [diff_succ]; simp [partialSum, sum_range_succ]
  rw [← diff_conv, show conv (partialSum f) g = conv g (partialSum f) from
    funext (conv_comm _ _), diff_conv, h, conv_comm]

theorem comparison_prefix (u : Seq) (n : ℕ) :
    P u (n+1) - m (n+1) = conv (S u) (diff (T u)) n :=
  (comparison u n).trans (by_parts _ _ _)

theorem P_nonneg {u : Seq} (hu : ∀ i, 0 ≤ u i) (n : ℕ) : 0 ≤ P u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [P_step, conv]
      exact sum_nonneg fun i _ => mul_nonneg (hu i) (ih (n-i) (by omega))

theorem P_mono {u w : Seq} (hu : ∀ i, 0 ≤ u i) (n : ℕ)
    (hw : ∀ i < n, u i ≤ w i) : P u n ≤ P w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [P_step, P_step, conv, conv]
      refine sum_le_sum fun i hi => ?_
      have h := hw i (mem_range.mp hi)
      exact mul_le_mul h (ih (n-i) (by omega) (fun j hj => hw j (by omega)))
        (P_nonneg hu _) ((hu i).trans h)

theorem m_rec (n : ℕ) : m (n+3) = 4*m (n+2) - 2*m (n+1) := by
  have aux : conv (tail (tail v)) m n =
      2 * conv (tail v) m n - conv v m n := by
    unfold conv
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [v, tail, Nat.cast_add, Nat.cast_one]
    ring
  have h1 := m_step n
  have h2 := m_step (n+1)
  have h3 := m_step (n+2)
  rw [conv_left] at h2
  rw [conv_left, conv_left, aux] at h3
  change m (n+2) = 2 * m (n+1) + _ at h2
  change m (n+3) = 2 * m (n+2) + (3 * m (n+1) + _) at h3
  linarith

@[simp] theorem m_one : m 1 = 2 := by rw [m_step 0]; simp [v]
@[simp] theorem m_two : m 2 = 7 := by rw [m_step 1, conv_left]; norm_num [tail, v]

theorem m_nonneg (n : ℕ) : 0 ≤ m n := P_nonneg (u := v) (by intro i; unfold v; omega) n

theorem m_triple (n : ℕ) : 3*m (n+1) ≤ m (n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [m_rec]
    linarith [m_nonneg (n+1)]

theorem m_double (n : ℕ) : 2*m n ≤ m (n+1) := by
  cases n with
  | zero => norm_num
  | succ n => linarith [m_triple n, m_nonneg (n+1)]

theorem m_pos (n : ℕ) : 0 < m n := by
  induction n with
  | zero => simp
  | succ n ih => linarith [m_double n]

theorem m_upper (n : ℕ) : m (n+1) ≤ 4*m n := by
  match n with
  | 0 | 1 => norm_num
  | n+2 => rw [m_rec]; linarith [m_nonneg (n+1)]

theorem diff_m_nonneg (n : ℕ) : 0 ≤ diff m n := by
  cases n with
  | zero => simp
  | succ n => rw [diff_succ]; linarith [m_nonneg n, m_double n]

@[simp] theorem W_zero : W 0 = 1 := by simp [W]
theorem W_step (n : ℕ) : W (n+1) = conv m (tail m) n + m (n+1) := by
  rw [W, conv_right, m_zero, mul_one]

theorem m_le_W (n : ℕ) : m n ≤ W n := by
  have h := single_le_sum (f := fun i => m i * m (n-i))
    (s := range (n+1)) (fun i _ => mul_nonneg (m_nonneg i) (m_nonneg _))
    (mem_range.mpr (Nat.zero_lt_succ n))
  simpa [W, conv] using h

theorem W_pos (n : ℕ) : 0 < W n := (m_pos n).trans_le (m_le_W n)

theorem W_double (n : ℕ) : 2*W n < W (n+1) := by
  rw [W_step]
  have h : 2 * W n ≤ conv m (tail m) n := by
    rw [W, conv, mul_sum, conv]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (m_double _) (m_nonneg i)
  linarith [m_pos (n+1)]

theorem W_upper (n : ℕ) : W (n+1) ≤ 8*W n := by
  rw [W_step]
  have h : conv m (tail m) n ≤ 4 * W n := by
    rw [W, conv, conv, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm 4]
    exact mul_le_mul_of_nonneg_left (m_upper _) (m_nonneg i)
  linarith [m_upper n, m_le_W n]

theorem W_mono : StrictMono W := strictMono_nat_of_lt_succ fun n => by
  linarith [W_pos n, W_double n]

@[simp] theorem delta_zero : Δ 0 = 1 := by simp [Δ]
theorem delta_succ (n : ℕ) : Δ (n+1) = W (n+1) - W n := rfl
theorem delta_le_W (n : ℕ) : Δ n ≤ W n := by
  cases n with
  | zero => simp
  | succ n => rw [delta_succ]; linarith [W_pos n]

theorem W_lt_delta (n : ℕ) : W n < Δ (n+1) := by
  rw [delta_succ]; linarith [W_double n]

theorem delta_mono : StrictMono Δ := strictMono_nat_of_lt_succ fun n =>
  (delta_le_W n).trans_lt (W_lt_delta n)

theorem delta_pos (n : ℕ) : 0 < Δ n :=
  (show 0 < Δ 0 by simp).trans_le (delta_mono.monotone (Nat.zero_le n))

theorem delta_bound (n : ℕ) : (n : ℤ) < Δ n := by
  induction n with
  | zero => simp
  | succ n ih => have h : Δ n < Δ (n+1) := delta_mono (Nat.lt_succ_self n); omega

theorem leading_min {u : Seq} (hu : ∀ i, 0 ≤ u i) {n : ℕ}
    (hs : ∀ i < n, 0 ≤ S u i) : m n ≤ P u n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← sub_nonneg, comparison_prefix, T, diff_conv, conv]
    refine sum_nonneg fun i hi => mul_nonneg (hs i (mem_range.mp hi)) ?_
    exact sum_nonneg fun j _ => mul_nonneg (P_nonneg hu j) (diff_m_nonneg _)

theorem lower_bound {u : Seq} (hu : ∀ i, 0 ≤ u i) {n : ℕ}
    (hs : ∀ i < n+1, 0 ≤ S u i) :
    conv (S u) Δ n ≤ P u (n+1) - m (n+1) := by
  rw [comparison_prefix, T, Δ, W, diff_conv, diff_conv, conv, conv]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hs i (mem_range.mp hi))
  apply sum_le_sum
  intro j hj
  have := mem_range.mp hj
  exact mul_le_mul_of_nonneg_right
    (leading_min hu fun k hk => hs k (by omega)) (diff_m_nonneg _)

theorem change_bound {u : Seq} (hu : ∀ i, 0 ≤ u i) {n : ℕ}
    (hs : ∀ i < n+1, 0 ≤ S u i) {i : ℕ} (hi : i < n+1) :
    S u i * Δ (n-i) ≤ P u (n+1) - m (n+1) := by
  refine le_trans ?_ (lower_bound hu hs)
  exact single_le_sum (f := fun j => S u j * Δ (n-j))
    (fun j hj => mul_nonneg (hs j (mem_range.mp hj)) (delta_pos _).le) (mem_range.mpr hi)

/-!
## Parameter lists
An order-n parameter list is a permutation of 0,…,n. Add one to every entry:
the head gives b, and the next n entries are the first row.
`pad r p` leaves the first r entries in order and inserts the permutation p.
-/

abbrev Row := List ℕ
def IsPerm (k : ℕ) (p : Row) : Prop := p.Perm (List.range k)
def perms (k : ℕ) : Finset Row := (List.range k).permutations.toFinset
@[simp] theorem mem_perms {k : ℕ} {p : Row} : p ∈ perms k ↔ IsPerm k p := by
  simp [perms, List.mem_permutations, IsPerm]

def idx (p : Row) (i : ℕ) := p[i]?.getD 0
def b (x : Row) : ℤ := idx x 0 + 1
def a (x : Row) (i : ℕ) : ℤ := idx x (i+1) + 1
def u (x : Row) (i : ℕ) : ℤ := b x ^ i * a x i
def value (n : ℕ) (x : Row) := permanent (H (b x) (a x) n)
def gap (n : ℕ) (x : Row) := value n x - m n

theorem value_eq (n : ℕ) (x : Row) : value n x = P (u x) n := permanent_eq_P _ _ _
theorem gap_eq (n : ℕ) (x : Row) : gap n x = P (u x) n - m n := by rw [gap, value_eq]
theorem b_pos (x : Row) : 1 ≤ b x := by unfold b; omega
theorem a_pos (x : Row) (i : ℕ) : 1 ≤ a x i := by unfold a; omega
theorem u_nonneg (x : Row) (i : ℕ) : 0 ≤ u x i := by
  unfold u
  exact mul_nonneg (pow_nonneg (by linarith [b_pos x]) _) (by linarith [a_pos x i])

theorem IsPerm.len {p : Row} {k : ℕ} (hp : IsPerm k p) : p.length = k :=
  (List.Perm.length_eq hp).trans List.length_range

theorem idx_get {p : Row} {i : ℕ} (hi : i < p.length) : idx p i = p[i] := by
  simp [idx, List.getElem?_eq_getElem hi]

theorem IsPerm.inj {p : Row} {k : ℕ} (hp : IsPerm k p)
    {i j : ℕ} (hi : i < k) (hj : j < k) (h : idx p i = idx p j) : i = j := by
  have hn := (List.Perm.nodup_iff hp).mpr List.nodup_range
  rw [idx_get (by rw [hp.len]; exact hi), idx_get (by rw [hp.len]; exact hj)] at h
  exact hn.getElem_inj_iff.mp h

theorem IsPerm.lt {p : Row} {k : ℕ} (hp : IsPerm k p)
    {i : ℕ} (hi : i < k) : idx p i < k := by
  have he : i < p.length := by rwa [hp.len]
  rw [idx_get he]
  exact List.mem_range.mp ((List.Perm.mem_iff hp).mp (List.getElem_mem he))

def pad (r : ℕ) (p : Row) : Row := List.range r ++ p.map (r + ·)

theorem pad_inj (r : ℕ) : Function.Injective (pad r) := by
  intro p q h
  have hm : p.map (r + ·) = q.map (r + ·) := List.append_cancel_left h
  exact List.map_injective_iff.mpr (fun _ _ => Nat.add_left_cancel) hm

theorem IsPerm.pad {k : ℕ} {p : Row} (hp : IsPerm k p) (r : ℕ) :
    IsPerm (r+k) (A403329.pad r p) := by
  rw [IsPerm, List.range_add]
  exact (List.Perm.map (r + ·) hp).append_left _

theorem idx_pad_lt (p : Row) {i r : ℕ} (h : i < r) : idx (pad r p) i = i := by
  have hi : i < (List.range r).length := by simpa
  simp [idx, pad, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem idx_pad_add (r : ℕ) (p : Row) {i : ℕ} (h : i < p.length) :
    idx (pad r p) (r+i) = r + idx p i := by
  rw [idx, pad, List.getElem?_append_right (by simp)]
  simp [idx, List.getElem?_eq_getElem h]

theorem unpad {r k : ℕ} {x : Row} (hx : IsPerm (r+k) x)
    (h : ∀ i < r, idx x i = i) : ∃ p, IsPerm k p ∧ pad r p = x := by
  have ht : x.take r = List.range r := by
    refine List.ext_getElem (by simp [hx.len]) fun i _ hi => ?_
    have hi' : i < r := by simpa using hi
    rw [List.getElem_take, List.getElem_range]
    exact (idx_get (p := x) (i := i) (by rw [hx.len]; omega)).symm.trans (h i hi')
  have he := List.take_append_drop r x
  rw [ht] at he
  have hd : (x.drop r).Perm ((List.range k).map (r + ·)) := by
    apply (List.perm_append_left_iff (List.range r)).mp
    rw [he, ← List.range_add]
    exact hx
  let p := (x.drop r).map (· - r)
  refine ⟨p, ?_, ?_⟩
  · have hm := hd.map (· - r)
    simpa [IsPerm, p, List.map_map, Function.comp_def] using hm
  · have hm : p.map (r + ·) = x.drop r := by
      unfold p
      rw [List.map_map]
      refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
      intro y hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp (hd.mem_iff.mp hy)
      simp
    rw [pad, hm, he]

/-- Among distinct nonnegative integers the initial segment has minimum sum.
Count the deficits below k, over the intersection with the initial segment. -/
theorem prefix_min (f : ℕ → ℕ) (k : ℕ)
    (hf : ∀ i < k, ∀ j < k, f i = f j → i = j) :
    0 ≤ ∑ i ∈ range k, ((f i : ℤ) - i) := by
  let g := fun j : ℕ => (k : ℤ) - j
  let s := (range k).image f
  have h1 : ∑ j ∈ s, g j ≤ ∑ j ∈ s ∩ range k, g j := by
    rw [← neg_le_neg_iff, ← sum_neg_distrib, ← sum_neg_distrib]
    refine sum_le_sum_of_subset_of_nonneg inter_subset_left ?_
    intro j hj hn
    have hj' : ¬j < k := fun hl => hn (mem_inter.mpr ⟨hj, mem_range.mpr hl⟩)
    unfold g
    omega
  have h2 : ∑ j ∈ s ∩ range k, g j ≤ ∑ j ∈ range k, g j := by
    refine sum_le_sum_of_subset_of_nonneg inter_subset_right ?_
    intro j hj _
    have := mem_range.mp hj
    unfold g
    omega
  have h := h1.trans h2
  unfold s at h
  rw [sum_image (fun i hi j hj => hf i (mem_range.mp hi) j (mem_range.mp hj))] at h
  simp only [g, sum_sub_distrib] at h ⊢
  linarith

def offset (p : Row) (i : ℕ) : ℤ := idx p i - (i : ℤ)
theorem offset_sum {k : ℕ} {p : Row} (hp : IsPerm k p) {j : ℕ} (hj : j ≤ k) :
    0 ≤ ∑ i ∈ range j, offset p i :=
  prefix_min (idx p) j (fun _ hi _ hl => hp.inj (hi.trans_le hj) (hl.trans_le hj))

theorem u_one {x : Row} (hb : b x = 1) (i : ℕ) :
    u x i - v i = offset x (i+1) := by
  simp only [u, hb, one_pow, one_mul, a, v, offset, Nat.cast_add, Nat.cast_one]
  ring

theorem prefix_nonneg {x : Row} {n : ℕ} (hx : IsPerm (n+1) x) (hb : b x = 1)
    (i : ℕ) (hi : i < n) : 0 ≤ S (u x) i := by
  have h := offset_sum hx (j := i+2) (by omega)
  have hz : offset x 0 = 0 := by unfold offset; unfold b at hb; omega
  rw [sum_range_succ', hz, add_zero] at h
  simpa only [S, partialSum, u_one hb] using h

theorem sorted_prefix {x : Row} {n r : ℕ} (hx : IsPerm (n+1) x) (hb : b x = 1)
    (hr : r ≤ n+1) (hl : gap n x < Δ (n+1-r)) : ∀ i < r, idx x i = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => unfold b at hb; omega
    | succ i =>
      cases n with
      | zero => omega
      | succ n =>
        have hs := prefix_nonneg hx hb
        have h := change_bound (u_nonneg x) hs (i := i) (by omega)
        rw [gap_eq] at hl
        have hd : Δ (n+1+1-r) ≤ Δ (n-i) := delta_mono.monotone (by omega)
        have he : S (u x) i ≤ 0 := by
          by_contra! hn
          have hm := mul_le_mul_of_nonneg_right (show 1 ≤ S (u x) i by omega)
            (delta_pos (n-i)).le
          linarith
        have ha : 0 ≤ ∑ j ∈ range i, (u x j - v j) := by
          cases i with
          | zero => simp
          | succ i => exact hs i (by omega)
        rw [S, partialSum, sum_range_succ, u_one hb] at he
        have hidx : idx x (i+1) ≥ i+1 := by
          by_contra! hlt
          have heq := hx.inj (i := idx x (i+1)) (j := i+1) (by omega) (by omega)
          have := heq (ih _ hlt (by omega))
          omega
        unfold offset at he
        omega

/-- Here t is the original one-based row position, since x starts with b. -/
theorem first_change {n t : ℕ} {x : Row} (hx : IsPerm (n+1) x)
    (hb : b x = 1) (ht : t ≤ n) (he : ∀ i < t, idx x i = i) (h : idx x t ≠ t) :
    t < n ∧ Δ (n-t) ≤ gap n x := by
  constructor
  · have hu := hx.lt (i := t) (by omega)
    by_contra! hn
    exact h (hx.inj hu (by omega) (he _ (by omega)))
  · by_contra! hl
    have hs := sorted_prefix hx hb (r := t+1) (by omega)
      (by rw [Nat.add_sub_add_right]; exact hl)
    exact h (hs _ (by omega))

/-!
## Separation for b > 1

When the first row starts with 1, compare with the weights 1,6,12,24,…
The estimate W(j+1) ≤ 8 W(j) suffices since m grows at least ninefold in two steps.
-/

@[simp] theorem m_three : m 3 = 24 := by norm_num [m_rec 0]
@[simp] theorem m_four : m 4 = 82 := by norm_num [m_rec 1]
@[simp] theorem m_five : m 5 = 280 := by norm_num [m_rec 2]

@[simp] theorem W_one : W 1 = 4 := by norm_num [W, conv, sum_range_succ]
@[simp] theorem W_two : W 2 = 18 := by norm_num [W, conv, sum_range_succ]
@[simp] theorem W_three : W 3 = 76 := by norm_num [W, conv, sum_range_succ]
@[simp] theorem W_four : W 4 = 309 := by norm_num [W, conv, sum_range_succ]
@[simp] theorem W_five : W 5 = 1224 := by norm_num [W, conv, sum_range_succ]

def q : Seq
  | 0 => 1
  | i+1 => 6*2^i

def c := P q

theorem c_rec (n : ℕ) : c (n+2) = 3*c (n+1) + 4*c n := by
  have h : conv (tail q) c n = 2 * conv q c n + 4*c n := by
    rw [conv, conv, sum_range_succ', sum_range_succ']
    have he : (∑ i ∈ range n, tail q (i+1) * c (n-(i+1))) =
        2 * ∑ i ∈ range n, q (i+1) * c (n-(i+1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [tail, q, pow_succ]
      ring
    rw [he, Nat.sub_zero, show q 0 = 1 by rfl, show tail q 0 = 6 by rfl]
    ring
  have h1 : c (n+1) = conv q c n := P_step q n
  have h2 : c (n+2) = conv q c (n+1) := P_step q (n+1)
  rw [conv_left, h, ← h1, show q 0 = 1 by rfl] at h2
  linarith

theorem c_zero : c 0 = 1 := P_zero q
theorem c_one : c 1 = 1 := by rw [c, P_step, conv_zero, P_zero]; rfl
theorem c_two : c 2 = 7 := by norm_num [c_rec 0, c_one, c_zero]
theorem c_three : c 3 = 25 := by norm_num [c_rec 1, c_two, c_one]
theorem c_four : c 4 = 103 := by norm_num [c_rec 2, c_three, c_two]
theorem c_five : c 5 = 409 := by norm_num [c_rec 3, c_four, c_three]

theorem c_lower (n : ℕ) : m (n+2) ≤ c (n+2) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [c_two]
  | one => norm_num [c_three]
  | more n h1 h2 =>
    rw [c_rec (n+2), m_rec (n+1)]
    linarith [m_upper (n+2), m_nonneg (n+2)]

theorem c_surplus (n : ℕ) : 2*m (n+2) ≤ c (n+4) - m (n+4) := by
  rw [c_rec (n+2), m_rec (n+1)]
  linarith [m_upper (n+2), c_lower n, c_lower (n+1)]

theorem W_half (n : ℕ) : W ((n+7)/2) < 2*m (n+4) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => norm_num
  | more n h _ =>
    rw [show (n+2+7)/2 = (n+7)/2+1 by omega]
    linarith [W_upper ((n+7)/2), m_triple (n+3), m_triple (n+4), m_pos (n+4)]

theorem c_separation {n : ℕ} (hn : 4 ≤ n) : W ((n+1)/2) < c n - m n := by
  obtain _ | _ | _ | _ | _ | _ | n := n
  all_goals try omega
  · norm_num [c_four]
  · norm_num [c_five]
  · exact (W_half n).trans_le (c_surplus (n+2))

private theorem q_le {n : ℕ} {x : Row} (hx : IsPerm (n+1) x)
    (hb : 2 ≤ b x) (ha : a x 0 = 1) (i : ℕ) (hi : i < n) : q i ≤ u x i := by
  cases i with
  | zero => simp [q, u, ha]
  | succ i =>
    have ha1 : a x (i+1) ≠ 1 := by
      intro h
      unfold a at h ha
      have := hx.inj (i := i+1+1) (j := 0+1) (by omega) (by omega) (by omega)
      omega
    have ha2 : a x (i+1) ≠ b x := by
      intro h
      unfold a b at h
      have := hx.inj (i := i+1+1) (j := 0) (by omega) (by omega) (by omega)
      omega
    have h : 6 ≤ b x * a x (i+1) := by
      have := a_pos x (i+1)
      rcases eq_or_lt_of_le hb with he | hl
      · rw [← he]; omega
      · exact (show (6 : ℤ) = 3*2 by decide).le.trans
          (mul_le_mul (by omega) (by omega) (by decide) (by omega))
    rw [q, u, pow_succ, mul_assoc, mul_comm 6]
    exact mul_le_mul (pow_le_pow_left₀ (by decide) hb _) h (by decide)
      (pow_nonneg (by omega) _)

private theorem u_pow {x : Row} {d : ℤ} (hd : 0 ≤ d) (hb : d ≤ b x) (i : ℕ) :
    d^i ≤ u x i := by
  have h := pow_le_pow_left₀ hd hb i
  exact h.trans (le_mul_of_one_le_right (pow_nonneg (hd.trans hb) i) (a_pos x i))

private theorem large_first {x : Row} (hb : 2 ≤ b x) (ha : 3 ≤ a x 0)
    (i : ℕ) : 0 ≤ S (u x) i := by
  have h0 : 1 ≤ u x 0 - v 0 := by simpa [u, v] using (show 1 ≤ a x 0 - 2 by omega)
  have h1 : -1 ≤ u x 1 - v 1 := by
    have h := u_pow (by decide) hb 1
    norm_num [v] at h ⊢
    omega
  induction i with
  | zero => simpa [S, partialSum] using (show 0 ≤ u x 0 - v 0 by omega)
  | succ i ih =>
    rw [S, partialSum, sum_range_succ]
    cases i with
    | zero => rw [sum_range_succ, sum_range_zero, zero_add]; norm_num only [Nat.zero_add]; omega
    | succ i =>
      have h2 : v (i+2) ≤ 2^(i+2) := by
        clear ih h0 h1
        induction i with
        | zero => norm_num [v]
        | succ i ih =>
          rw [pow_succ]
          unfold v at *
          omega
      exact add_nonneg ih (sub_nonneg.mpr (h2.trans (u_pow (by decide) hb _)))

private theorem large_b {x : Row} (hb : 3 ≤ b x) (ha : 2 ≤ a x 0) (n : ℕ) :
    5 * W n ≤ P (u x) (n+3) - m (n+3) := by
  have hv : ∀ i, v i ≤ u x i := by
    intro i
    cases i with
    | zero => simpa [u, v] using ha
    | succ i =>
      refine le_trans ?_ (u_pow (by decide) hb _)
      induction i with
      | zero => norm_num [v]
      | succ i ih =>
        rw [pow_succ]
        unfold v at *
        omega
  have ht (j : ℕ) : W j ≤ T (u x) j := by
    unfold W T conv
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (m_nonneg _)
    exact P_mono (u := v) (by intro i; unfold v; omega) i (fun i _ => hv i)
  have h2 : 5 ≤ u x 2 - v 2 := by
    have h := u_pow (by decide) hb 2
    norm_num [v] at h ⊢
    omega
  rw [comparison, conv]
  have h := single_le_sum (s := range (n+3))
    (f := fun i => (u x i - v i) * T (u x) (n+2-i))
    (fun i _ => mul_nonneg (sub_nonneg.mpr (hv i)) ((W_pos _).le.trans (ht _)))
    (mem_range.mpr (show 2 < n+3 by omega))
  simp only [Nat.add_sub_cancel] at h
  exact (mul_le_mul h2 (ht n) (W_pos n).le (by omega)).trans h

theorem separation {n : ℕ} {x : Row} (hn : 4 ≤ n) (hx : IsPerm (n+1) x)
    (hb : 1 < b x) : W ((n+1)/2) < gap n x := by
  rw [gap_eq]
  by_cases ha : a x 0 = 1
  · have h : c n ≤ P (u x) n := P_mono (u := q)
      (by rintro (_ | i) <;> simp [q]) n (q_le hx hb ha)
    linarith [c_separation hn]
  have hd : b x ≠ a x 0 := by
    intro h
    unfold a b at h
    have := hx.inj (i := 0) (j := 0+1) (by omega) (by omega) (by omega)
    omega
  have ha' := a_pos x 0
  by_cases h3 : 3 ≤ a x 0
  · obtain _ | n := n
    · omega
    have h := change_bound (u_nonneg x) (n := n)
      (fun i _ => large_first hb h3 i) (i := 0) (by omega)
    have hs : 1 ≤ S (u x) 0 := by simp [S, partialSum, u, v]; omega
    have hw : W ((n+1+1)/2) < Δ n := by
      obtain _ | n := n
      · omega
      exact (W_mono.monotone (show (n+1+1+1)/2 ≤ n by omega)).trans_lt (W_lt_delta n)
    have he := mul_le_mul_of_nonneg_right hs (delta_pos n).le
    simp only [Nat.sub_zero] at h
    linarith
  · obtain _ | _ | _ | n := n
    all_goals try omega
    have h := large_b (x := x) (by omega) (by omega) n
    refine lt_of_lt_of_le ?_ h
    by_cases h6 : 3 ≤ n
    · have := W_mono.monotone (show (n+3+1)/2 ≤ n by omega)
      linarith [W_pos n]
    · interval_cases n <;> first | omega | norm_num

theorem minimum {n : ℕ} (hn : 4 ≤ n) {x : Row} (hx : IsPerm (n+1) x) :
    m n ≤ value n x := by
  rcases eq_or_lt_of_le (b_pos x) with hb | hb
  · rw [value_eq]
    exact leading_min (u_nonneg x) (prefix_nonneg hx hb.symm)
  · have h := separation hn hx hb
    unfold gap at h
    linarith [W_pos ((n+1)/2)]

/-!
## Linear and quadratic tail formulae
A k-term tail p is zero-based. For n = l+k its parameter list is pad (l+1) p.
The additional fixed entry is the subdiagonal label.
-/

def D (k : ℕ) (p : Row) : ℤ :=
  ∑ i ∈ range k, offset p i * W (k-1-i)

def corrected (k : ℕ) (p : Row) : ℤ := D k p + (idx p 0 : ℤ)^2

theorem D_parts (k : ℕ) (p : Row) :
    D (k+1) p = conv (partialSum (offset p)) Δ k := by
  simpa only [D, Nat.add_sub_cancel, conv, Δ] using by_parts (offset p) W k

theorem offset_total {k : ℕ} {p : Row} (hp : IsPerm k p) :
    ∑ i ∈ range k, offset p i = 0 := by
  have hi : Set.InjOn (idx p) (range k : Finset ℕ) := by
    intro i hi j hj
    exact hp.inj (mem_range.mp hi) (mem_range.mp hj)
  have he : (range k).image (idx p) = range k := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, him, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (hp.lt (mem_range.mp him))
    · rw [card_image_iff.mpr hi]
  unfold offset
  rw [sum_sub_distrib, ← sum_image (f := fun i : ℕ => (i : ℤ)) hi, he, sub_self]

theorem D_exact {k : ℕ} {p : Row} (hp : IsPerm (k+1) p) :
    D (k+1) p = ∑ i ∈ range k, partialSum (offset p) i * Δ (k-i) := by
  have h : partialSum (offset p) k = 0 := offset_total hp
  rw [D_parts, conv, sum_range_succ, h, zero_mul, add_zero]

theorem D_term {k : ℕ} {p : Row} (hp : IsPerm (k+1) p) {i : ℕ} (hi : i ≤ k) :
    partialSum (offset p) i * Δ (k-i) ≤ D (k+1) p := by
  rw [D_parts]
  exact single_le_sum (s := range (k+1))
    (f := fun j => partialSum (offset p) j * Δ (k-j))
    (fun j hj => mul_nonneg (offset_sum hp (mem_range.mp hj)) (delta_pos _).le)
    (mem_range.mpr (by omega))

theorem D_head {k : ℕ} {p : Row} (hp : IsPerm (k+1) p) :
    (idx p 0 : ℤ) * Δ k ≤ D (k+1) p := by
  simpa [partialSum, offset] using D_term hp (Nat.zero_le k)

theorem D_nonneg {k : ℕ} {p : Row} (hp : IsPerm k p) : 0 ≤ D k p := by
  cases k with
  | zero => simp [D]
  | succ k => exact (mul_nonneg (Int.natCast_nonneg _) (delta_pos k).le).trans (D_head hp)

theorem pad_b (l : ℕ) (p : Row) : b (pad (l+1) p) = 1 := by
  simp [b, idx_pad_lt p (Nat.zero_lt_succ l)]

theorem pad_before (l : ℕ) (p : Row) {i : ℕ} (hi : i < l) :
    u (pad (l+1) p) i - v i = 0 := by
  rw [u_one (pad_b _ _), offset, idx_pad_lt _ (by omega), sub_self]

theorem pad_after (l : ℕ) (p : Row) {i : ℕ} (hi : i < p.length) :
    u (pad (l+1) p) (l+i) - v (l+i) = offset p i := by
  rw [u_one (pad_b _ _), offset, show l+i+1 = l+1+i by omega, idx_pad_add _ _ hi]
  unfold offset
  omega

theorem P_pad (l : ℕ) (p : Row) {j : ℕ} (hj : j ≤ l) :
    P (u (pad (l+1) p)) j = m j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [← sub_eq_zero, comparison, conv]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [pad_before _ _ (by omega), zero_mul]

theorem T_pad (l : ℕ) (p : Row) {j : ℕ} (hj : j ≤ l) :
    T (u (pad (l+1) p)) j = W j := by
  rw [T, W, conv, conv]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [P_pad _ _ (by omega)]

theorem T_boundary (l : ℕ) (p : Row) (hp : 0 < p.length) :
    T (u (pad (l+1) p)) (l+1) = W (l+1) + idx p 0 := by
  let w := u (pad (l+1) p)
  have he : P w (l+1) - m (l+1) = idx p 0 := by
    rw [comparison, conv, sum_eq_single_of_mem l (mem_range.mpr (by omega))]
    · have hh := pad_after l p hp
      simp only [Nat.add_zero, offset, Nat.cast_zero, sub_zero] at hh
      simp [w, hh, T]
    · intro i hi hne
      have := mem_range.mp hi
      rw [show w i - v i = 0 from pad_before l p (by omega), zero_mul]
  have ha : conv (P w) (tail m) l = conv m (tail m) l := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show P w i = m i from P_pad l p (by omega)]
  change conv (P w) m (l+1) = _
  rw [conv_right, ha, W_step, m_zero, mul_one]
  linarith

theorem tail_sum {k : ℕ} {p : Row} (hp : IsPerm (k+1) p) (l : ℕ) :
    gap (l+(k+1)) (pad (l+1) p) =
      ∑ i ∈ range (k+1), offset p i * T (u (pad (l+1) p)) (k-i) := by
  rw [gap_eq, show l+(k+1) = l+k+1 by omega, comparison, conv,
    show l+k+1 = l+(k+1) by omega, sum_range_add]
  have hz : (∑ i ∈ range l, (u (pad (l+1) p) i - v i) *
      T (u (pad (l+1) p)) (l+k-i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [pad_before l p (mem_range.mp hi), zero_mul]
  rw [hz, zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [pad_after l p (by rw [hp.len]; exact mem_range.mp hi), Nat.add_sub_add_left]

theorem linear_tail {k : ℕ} {p : Row} (hp : IsPerm k p) (l : ℕ) (hl : k ≤ l+1) :
    gap (l+k) (pad (l+1) p) = D k p := by
  cases k with
  | zero => rw [gap_eq, P_pad l p (j := l+0) le_rfl]; simp [D]
  | succ k =>
    rw [tail_sum hp, D, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ => ?_
    rw [T_pad l p (by omega)]

theorem quadratic_tail {l : ℕ} {p : Row} (hp : IsPerm (l+2) p) :
    gap (l+(l+2)) (pad (l+1) p) = corrected (l+2) p := by
  rw [tail_sum hp, corrected, D, show l+2-1 = l+1 by omega, sum_range_succ',
    sum_range_succ' (fun i => offset p i * W (l+1-i)) (l+1)]
  have hs : (∑ i ∈ range (l+1), offset p (i+1) *
      T (u (pad (l+1) p)) (l+1-(i+1))) =
      ∑ i ∈ range (l+1), offset p (i+1) * W (l+1-(i+1)) := by
    refine sum_congr rfl fun i _ => ?_
    rw [T_pad l p (by omega)]
  rw [hs, Nat.sub_zero, T_boundary l p (by rw [hp.len]; omega)]
  simp only [offset, Nat.cast_zero]
  ring

theorem D_pad {k : ℕ} {p : Row} (hp : IsPerm k p) (r : ℕ) :
    D (r+k) (pad r p) = D k p := by
  rw [D, sum_range_add, D]
  have hz : (∑ i ∈ range r, offset (pad r p) i * W (r+k-1-i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [offset, idx_pad_lt _ (mem_range.mp hi), sub_self, zero_mul]
  rw [hz, zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [offset, idx_pad_add _ _ (by rw [hp.len]; exact mem_range.mp hi),
    show r+k-1-(r+i) = k-1-i by omega, offset]
  push_cast
  ring

/-!
## Bijection on every low fiber, including the critical order
`fiber n d` consists of all legal parameter permutations with permanent m n + d.
Its cardinality counts parameter lists, not distinct permanent values.
-/

def fiber (n : ℕ) (d : ℤ) := (perms (n+1)).filter (fun x => gap n x = d)
def mult (n : ℕ) (d : ℤ) := (fiber n d).card
def witnesses (k : ℕ) (f : Row → ℤ) (d : ℤ) := (perms k).filter (fun p => f p = d)
def count (k : ℕ) (d : ℤ) := (witnesses k (D k) d).card

theorem mem_fiber {n : ℕ} {d : ℤ} {x : Row} :
    x ∈ fiber n d ↔ IsPerm (n+1) x ∧ value n x = m n + d := by
  simp only [fiber, mem_filter, mem_perms, gap]
  rw [sub_eq_iff_eq_add, add_comm d]

/-- For n ≥ 2 the matrix determines all parameters. -/
theorem recover_parameters {n : ℕ} (hn : 2 ≤ n) {x y : Row}
    (hx : IsPerm (n+1) x) (hy : IsPerm (n+1) y)
    (he : H (b x) (a x) n = H (b y) (a y) n) : x = y := by
  refine List.ext_getElem (hx.len.trans hy.len.symm) fun i hi hj => ?_
  rw [← idx_get hi, ← idx_get hj]
  cases i with
  | zero =>
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ =>
      M ⟨1, by omega⟩ ⟨0, by omega⟩) he
    simpa [H, b] using h
  | succ j =>
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ =>
      M ⟨0, by omega⟩ ⟨j, by rw [hx.len] at hi; omega⟩) he
    simpa [H, a] using h

/-- The cardinality computed on lists also counts distinct matrices. -/
theorem matrix_count {n : ℕ} (hn : 2 ≤ n) (d : ℤ) :
    ((fiber n d).image (fun x => H (b x) (a x) n)).card = mult n d := by
  apply card_image_iff.mpr
  intro x hx y hy
  exact recover_parameters hn (mem_fiber.mp hx).1 (mem_fiber.mp hy).1

/-- Equality as sets of actual parameter lists. The map on the right is injective. -/
theorem fiber_image {n k l : ℕ} (hn : 4 ≤ n) (hl : n = l+k)
    {f : Row → ℤ} (hf : ∀ p, IsPerm k p → gap n (pad (l+1) p) = f p)
    {d : ℤ} (hd : d < Δ k) (hw : d ≤ W ((n+1)/2)) :
    fiber n d = (witnesses k f d).image (pad (l+1)) := by
  ext x
  simp only [fiber, witnesses, mem_image, mem_filter, mem_perms]
  constructor
  · rintro ⟨hx, he⟩
    have hb : b x = 1 := by
      rcases eq_or_lt_of_le (b_pos x) with hb | hb
      · exact hb.symm
      · have := separation hn hx hb
        omega
    have h1 : n+1 = l+1+k := by omega
    have hs := sorted_prefix hx hb (r := l+1) (by omega)
      (by rw [he, show n+1-(l+1) = k by omega]; exact hd)
    obtain ⟨p, hp, rfl⟩ := unpad (r := l+1) (k := k) (by rwa [← h1]) hs
    exact ⟨p, ⟨hp, (hf p hp).symm.trans he⟩, rfl⟩
  · rintro ⟨p, ⟨hp, he⟩, rfl⟩
    exact ⟨by rw [show n+1 = l+1+k by omega]; exact hp.pad _, (hf p hp).trans he⟩

theorem tail_theorem {n k : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n+1)
    {d : ℤ} (hd : d < Δ k) :
    fiber n d = (witnesses k (D k) d).image (pad (n-k+1)) := by
  refine fiber_image hn (by omega) ?_ hd ?_
  · intro p hp
    exact (show gap n (pad (n-k+1) p) = gap (n-k+k) (pad (n-k+1) p) by
      rw [Nat.sub_add_cancel (show k ≤ n by omega)]).trans (linear_tail hp _ (by omega))
  · exact (hd.le.trans (delta_le_W k)).trans (W_mono.monotone (by omega))

theorem stability {n k : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n+1)
    {d : ℤ} (hd : d < Δ k) : mult n d = count k d := by
  rw [mult, tail_theorem hn hk hd, card_image_of_injective _ (pad_inj _)]
  rfl

theorem boundary_theorem {k : ℕ} (hk : 3 ≤ k) {d : ℤ} (hd : d ≤ W (k-1)) :
    fiber (2*k-2) d = (witnesses k (corrected k) d).image (pad (k-1)) := by
  obtain _ | _ | k := k
  all_goals try omega
  rw [show k+2-1 = k+1 by omega] at hd ⊢
  refine fiber_image (by omega) (by omega) ?_ (hd.trans_lt (W_lt_delta _)) ?_
  · intro p hp
    rw [show 2*(k+2)-2 = k+(k+2) by omega]
    exact quadratic_tail hp
  · rwa [show (2*(k+2)-2+1)/2 = k+1 by omega]

theorem boundary_count {k : ℕ} (hk : 3 ≤ k) {d : ℤ} (hd : d ≤ W (k-1)) :
    mult (2*k-2) d = (witnesses k (corrected k) d).card := by
  rw [mult, boundary_theorem hk hd, card_image_of_injective _ (pad_inj _)]

theorem zero_loss (k : ℕ) : D k (List.range k) = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have h : i < (List.range k).length := by simpa using mem_range.mp hi
  rw [offset, idx_get h, List.getElem_range, sub_self, zero_mul]

theorem attained (n : ℕ) : value n (List.range (n+1)) = m n := by
  have he : pad (n+1) [] = List.range (n+1) := by simp [pad]
  have h := linear_tail (k := 0) (p := []) (List.Perm.refl _) n (by omega)
  rw [he, gap, Nat.add_zero, show D 0 [] = 0 by simp [D]] at h
  exact sub_eq_zero.mp h

/-!
## Sharpness at the left endpoint of each stability interval
-/

/-- Swap the first two of t+2 positions. -/
def front (t : ℕ) : Row := 1 :: 0 :: List.range' 2 t

theorem front_perm (t : ℕ) : IsPerm (t+2) (front t) := by
  rw [IsPerm, List.range_eq_range', List.range'_succ, List.range'_succ]
  exact List.Perm.swap _ _ _

@[simp] theorem front_head (t : ℕ) : idx (front t) 0 = 1 := rfl

theorem front_offset (t : ℕ) {i : ℕ} (hi : i < t) :
    offset (front t) (i+2) = 0 := by
  have he : i < (List.range' 2 t).length := by simpa
  change (idx (List.range' 2 t) i : ℤ) - ↑(i+2) = 0
  rw [idx_get he, List.getElem_range']
  omega

theorem front_loss (t : ℕ) : D (t+2) (front t) = Δ (t+1) := by
  rw [D, sum_range_succ', sum_range_succ' (fun i => offset (front t) (i+1) *
    W (t+2-1-(i+1))) t]
  have hz : (∑ i ∈ range t, offset (front t) (i+2) * W (t+2-1-(i+2))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [front_offset t (mem_range.mp hi), zero_mul]
  rw [hz, delta_succ]
  norm_num [offset, show idx (front t) 1 = 0 by rfl]
  ring

private theorem tight_prefix {t : ℕ} {p : Row} (hp : IsPerm (t+2) p)
    (h0 : idx p 0 ≠ 0) (hd : D (t+2) p ≤ Δ (t+1)) :
    ∀ i < t+2, partialSum (offset p) i = if i = 0 then 1 else 0 := by
  have hm := D_head hp
  have hpos := delta_pos (t+1)
  have h1 : idx p 0 = 1 := by
    by_contra hn
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ idx p 0 by omega) hpos.le
    linarith
  have he : D (t+2) p = Δ (t+1) := by
    rw [h1] at hm
    norm_num at hm
    exact le_antisymm hd hm
  have hfirst : partialSum (offset p) 0 = 1 := by simp [partialSum, offset, h1]
  rw [D_parts, conv, sum_range_succ', hfirst, Nat.sub_zero, one_mul, add_eq_right] at he
  have hz := (sum_eq_zero_iff_of_nonneg (s := range (t+1))
    (f := fun j => partialSum (offset p) (j+1) * Δ (t+1-(j+1)))
    (fun j hj => mul_nonneg (offset_sum hp (by have := mem_range.mp hj; omega))
      (delta_pos _).le)).mp he
  rintro (_ | i) hi
  · exact hfirst
  · rw [if_neg (Nat.succ_ne_zero i)]
    exact (mul_eq_zero.mp (hz i (mem_range.mpr (by omega)))).resolve_right
      (delta_pos _).ne'

theorem front_unique {t : ℕ} {p : Row} (hp : IsPerm (t+2) p) (h0 : idx p 0 ≠ 0)
    (hd : D (t+2) p ≤ Δ (t+1)) : p = front t := by
  have hf := front_perm t
  have hs (i : ℕ) (hi : i < t+2) : partialSum (offset p) i =
      partialSum (offset (front t)) i := by
    rw [tight_prefix hp h0 hd i hi, tight_prefix hf (by simp) (front_loss t).le i hi]
  refine List.ext_getElem (hp.len.trans hf.len.symm) fun i hi hj => ?_
  have hi' : i < t+2 := by rwa [← hp.len]
  have he : offset p i = offset (front t) i := by
    cases i with
    | zero => simpa [partialSum] using hs 0 hi'
    | succ i =>
      have h := hs (i+1) hi'
      rw [partialSum, partialSum, sum_range_succ, sum_range_succ (offset (front t))] at h
      exact add_left_cancel ((congrArg (· + offset p (i+1)) (hs i (by omega)).symm).trans h)
  rw [offset, offset, idx_get hi, idx_get hj] at he
  omega

theorem edge_first {k : ℕ} {p : Row} (hp : IsPerm (k+2) p) (h : idx p 0 ≠ 0) :
    Δ (k+1) ≤ D (k+2) p ∧ (D (k+2) p = Δ (k+1) ↔ p = front k) := by
  have hl := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ idx p 0 by omega)
    (delta_pos (k+1)).le
  rw [one_mul] at hl
  exact ⟨hl.trans (D_head hp), fun he => front_unique hp h he.le,
    fun he => he.symm ▸ front_loss k⟩

theorem one_missing {k : ℕ} (hk : 3 ≤ k) :
    mult (2*k-2) (Δ (k-1)) + 1 = count k (Δ (k-1)) := by
  rw [boundary_count hk (delta_le_W _), count]
  obtain _ | _ | t := k
  all_goals try omega
  rw [show t+2-1 = t+1 by omega]
  have he : witnesses (t+2) (D (t+2)) (Δ (t+1)) =
      insert (front t) (witnesses (t+2) (corrected (t+2)) (Δ (t+1))) := by
    ext p
    simp only [witnesses, mem_insert, mem_filter, mem_perms]
    constructor
    · rintro ⟨hp, hd⟩
      by_cases h0 : idx p 0 = 0
      · exact Or.inr ⟨hp, by simp [corrected, h0, hd]⟩
      exact Or.inl (front_unique hp h0 hd.le)
    · rintro (rfl | ⟨hp, hd⟩)
      · exact ⟨front_perm t, front_loss t⟩
      by_cases h0 : idx p 0 = 0
      · exact ⟨hp, by simpa [corrected, h0] using hd⟩
      have h1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ idx p 0 by omega)
        (delta_pos (t+1)).le
      have h2 : 0 < (idx p 0 : ℤ)^2 := by positivity
      unfold corrected at hd
      linarith [D_head hp]
  rw [he, card_insert_of_not_mem]
  simp [witnesses, corrected, front_loss]

/-- All multiplicities on the closed interval [0,x] agree at every order ≥ N. -/
def StableFrom (N : ℕ) (x : ℤ) : Prop :=
  ∀ n ≥ N, ∀ n' ≥ N, ∀ d : ℤ, 0 ≤ d → d ≤ x → mult n d = mult n' d

theorem sharp_threshold {k : ℕ} (hk : 3 ≤ k) {x : ℤ}
    (hx : Δ (k-1) ≤ x) (hx' : x < Δ k) (N : ℕ) :
    StableFrom N x ↔ 2*k-1 ≤ N := by
  constructor
  · intro hs
    by_contra! hn
    have h := hs (2*k-2) (by omega) (2*k-1) (by omega) _ (delta_pos _).le hx
    rw [stability (n := 2*k-1) (by omega) (by omega) (hx.trans_lt hx')] at h
    have := one_missing hk
    omega
  · intro h n hn n' hn' d _ hd
    rw [stability (by omega) (by omega) (hd.trans_lt hx'),
        stability (by omega) (by omega) (hd.trans_lt hx')]

theorem threshold_exists {x : ℤ} (hx : 14 ≤ x) :
    ∃! k : ℕ, 3 ≤ k ∧ Δ (k-1) ≤ x ∧ x < Δ k := by
  have he : ∃ k : ℕ, x < Δ k := ⟨x.toNat, by have := delta_bound x.toNat; omega⟩
  let k := Nat.find he
  have hl : x < Δ k := Nat.find_spec he
  have hk : 3 ≤ k := by
    by_contra! h
    have := delta_mono.monotone (show k ≤ 2 by omega)
    have hd : Δ 2 = 14 := by norm_num [delta_succ 1]
    omega
  have hb : Δ (k-1) ≤ x := le_of_not_gt (Nat.find_min he (show k-1 < k by omega))
  refine ⟨k, ⟨hk, hb, hl⟩, ?_⟩
  rintro j ⟨hj, h1, h2⟩
  have h3 := delta_mono.lt_iff_lt.mp (h1.trans_lt hl)
  have h4 := delta_mono.lt_iff_lt.mp (hb.trans_lt h2)
  omega

/-!
## Stabilization of any fixed rank
Ranks start at 1 and count distinct values. Subtracting m n preserves their order.
-/

def spectrum (n : ℕ) := (perms (n+1)).image (gap n)
def scores (k : ℕ) (f : Row → ℤ) := (perms k).image f
def below (s : Finset ℤ) (d : ℤ) := s.filter (· < d)
def HasRank (n r : ℕ) (d : ℤ) : Prop :=
  d ∈ spectrum n ∧ (below (spectrum n) d).card + 1 = r

theorem mem_spectrum (n : ℕ) (d : ℤ) : d ∈ spectrum n ↔ 0 < mult n d := by
  simp [spectrum, mult, fiber, card_pos, Finset.Nonempty]

theorem mem_scores (k : ℕ) (f : Row → ℤ) (d : ℤ) :
    d ∈ scores k f ↔ 0 < (witnesses k f d).card := by
  simp [scores, witnesses, card_pos, Finset.Nonempty]

theorem below_eq {n k : ℕ} {f : Row → ℤ} {x : ℤ}
    (h : ∀ d < x, mult n d = (witnesses k f d).card) :
    below (spectrum n) x = below (scores k f) x := by
  ext d
  simp only [below, mem_filter, mem_spectrum, mem_scores]
  by_cases hd : d < x
  · rw [h d hd]
  · simp [hd]

theorem stable_below {n k : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n+1)
    {x : ℤ} (hx : x ≤ Δ k) : below (spectrum n) x = below (scores k (D k)) x :=
  below_eq fun _ hd => stability hn hk (hd.trans_le hx)

/-- The set of stable tail losses contains the k distinct values 0, Δ₁,…,Δₖ₋₁. -/
theorem many_scores (k : ℕ) : k ≤ (below (scores k (D k)) (Δ k)).card := by
  let f (i : ℕ) := if i = 0 then (0 : ℤ) else Δ i
  have hi : Function.Injective f := by
    intro i j h
    by_cases h1 : i = 0
    · by_cases h2 : j = 0
      · exact h1.trans h2.symm
      simp [f, h1, h2, (delta_pos j).ne] at h
    · by_cases h2 : j = 0
      · simp [f, h1, h2, (delta_pos i).ne'] at h
      exact delta_mono.injective (by simpa [f, h1, h2] using h)
  have he : ((range k).image f).card = k := by rw [card_image_of_injective _ hi, card_range]
  refine he.ge.trans ?_
  apply card_le_card
  intro x hx
  obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
  have hik := mem_range.mp hi'
  rw [below, mem_filter, scores, mem_image]
  cases i with
  | zero =>
    exact ⟨⟨List.range k, mem_perms.mpr (List.Perm.refl _), zero_loss k⟩, delta_pos k⟩
  | succ i =>
    have hp := front_perm i
    have hlen : k-(i+2)+(i+2) = k := by omega
    refine ⟨⟨pad (k-(i+2)) (front i), mem_perms.mpr ?_, ?_⟩, delta_mono hik⟩
    · have h := hp.pad (k-(i+2))
      rw [hlen] at h
      exact h
    · have h := D_pad hp (k-(i+2))
      rw [hlen, front_loss] at h
      exact h

private theorem select_rank (s : Finset ℤ) {r : ℕ} (hr : 0 < r) (hs : r ≤ s.card) :
    ∃ d ∈ s, (below s d).card + 1 = r := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hne := card_pos.mp (hr.trans_le hs)
    let d := s.max' hne
    have hd : d ∈ s := max'_mem _ _
    have he : below s d = s.erase d := by
      ext x
      rw [below, mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.2.ne, h.1⟩,
        fun h => ⟨h.2, lt_of_le_of_ne (le_max' _ _ h.2) h.1⟩⟩
    have hc := card_erase_add_one hd
    rcases eq_or_lt_of_le hs with hr' | hr'
    · exact ⟨d, hd, by rw [he, hc, hr']⟩
    obtain ⟨y, hy, hy'⟩ := ih (s.erase d) (erase_ssubset hd) (by omega)
    have hy0 := mem_of_mem_erase hy
    have hy1 : y ≤ d := le_max' _ _ hy0
    have he' : below s y = below (s.erase d) y := by
      ext z
      rw [below, below, mem_filter, mem_filter, mem_erase]
      exact ⟨fun h => ⟨⟨(h.2.trans_le hy1).ne, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    exact ⟨y, hy0, he' ▸ hy'⟩

theorem fixed_rank {r k : ℕ} (hr : 0 < r) (hk : r ≤ k) :
    ∃ d : ℤ, 0 ≤ d ∧ d < Δ k ∧ 0 < count k d ∧
      ∀ n : ℕ, 4 ≤ n → 2*k ≤ n+1 → HasRank n r d ∧ mult n d = count k d := by
  obtain ⟨d, hd, hc⟩ := select_rank _ hr (hk.trans (many_scores k))
  obtain ⟨hds, hlt⟩ := mem_filter.mp hd
  have hp : 0 < count k d := (mem_scores _ _ _).mp hds
  have hd0 : 0 ≤ d := by
    obtain ⟨p, hm, rfl⟩ := mem_image.mp hds
    exact D_nonneg (mem_perms.mp hm)
  have he : below (below (scores k (D k)) (Δ k)) d = below (scores k (D k)) d := by
    ext x
    simp only [below, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlt⟩, h.2⟩⟩
  rw [he] at hc
  refine ⟨d, hd0, hlt, hp, ?_⟩
  intro n hn hkn
  have h := stability hn hkn hlt
  refine ⟨⟨(mem_spectrum n d).mpr (h.symm ▸ hp), ?_⟩, h⟩
  rwa [stable_below hn hkn hlt.le]

theorem eventually_fixed {r : ℕ} (hr : 0 < r) :
    ∃ d : ℤ, ∃ c : ℕ, 0 < c ∧ ∀ n ≥ max 4 (2*r-1), HasRank n r d ∧ mult n d = c := by
  obtain ⟨d, _, _, hp, h⟩ := fixed_rank hr le_rfl
  exact ⟨d, count r d, hp, fun n hn => h n (by omega) (by omega)⟩

/-!
## Small orders, the two lowest values, and sharpness for an initial set of ranks
-/

theorem order_one (x : Row) : value 1 x = a x 0 := by
  rw [value_eq, P_step, conv_zero, P_zero]
  simp [u]

theorem minimum_one : (∀ x, IsPerm 2 x → 1 ≤ value 1 x) ∧
    IsPerm 2 [1,0] ∧ value 1 [1,0] = 1 := by
  refine ⟨fun x _ => by rw [order_one]; exact a_pos x 0, List.Perm.swap 0 1 [], ?_⟩
  rw [order_one]
  rfl

private def eval2 (x : Row) := u x 0 ^ 2 + u x 1
private def eval3 (x : Row) := u x 0 * eval2 x + u x 1 * u x 0 + u x 2

private theorem value_two (x : Row) : value 2 x = eval2 x := by
  have h : P (u x) 1 = u x 0 := by rw [P_step, conv_zero, P_zero, mul_one]
  rw [value_eq, P_step, conv_left, conv_zero, h, P_zero]
  simp [eval2, tail, pow_two]

private theorem value_three (x : Row) : value 3 x = eval3 x := by
  have h1 : P (u x) 1 = u x 0 := by rw [P_step, conv_zero, P_zero, mul_one]
  have h2 := value_two x
  rw [value_eq] at h2
  rw [value_eq, P_step, conv_left, conv_left, conv_zero, h2, h1, P_zero]
  simp only [tail, eval3, mul_one]
  ring

private theorem small_check :
    ((List.range 3).permutations'.all fun x => decide (7 ≤ eval2 x)) = true ∧
    ((List.range 4).permutations'.all fun x =>
      decide (24 ≤ eval3 x ∧ (eval3 x = 24 → x = [0,1,2,3]))) = true := by
  decide +kernel

theorem minimum_all {n : ℕ} (hn : 2 ≤ n) {x : Row} (hx : IsPerm (n+1) x) :
    m n ≤ value n x := by
  by_cases h : 4 ≤ n
  · exact minimum h hx
  have hp := List.mem_permutations'.mpr hx
  interval_cases n
  · rw [value_two, m_two]
    exact of_decide_eq_true (List.all_eq_true.mp small_check.1 x hp)
  · rw [value_three, m_three]
    exact (of_decide_eq_true (List.all_eq_true.mp small_check.2 x hp)).1

theorem delta_two : Δ 2 = 14 := by norm_num [delta_succ 1]

private theorem perms_two : perms 2 = {(List.range 2), front 0} := by
  have he : perms 2 = (List.range 2).permutations'.toFinset := by
    ext p
    simp [IsPerm, List.mem_permutations']
  rw [he]
  decide +kernel

theorem first_two {n : ℕ} (hn : 4 ≤ n) :
    below (spectrum n) 14 = {0,3} ∧ mult n 0 = 1 ∧ mult n 3 = 1 := by
  have h := stable_below (k := 2) hn (by omega) delta_two.ge
  have h0 := stability (k := 2) hn (by omega) (d := 0) (by rw [delta_two]; decide)
  have h3 := stability (k := 2) hn (by omega) (d := 3) (by rw [delta_two]; decide)
  have hf : D 2 (front 0) = 3 := by
    rw [front_loss]
    norm_num [delta_succ 0]
  rw [h, h0, h3]
  simp [scores, below, count, witnesses, perms_two, zero_loss, hf,
    Finset.filter_insert, Finset.filter_singleton]

theorem minimum_unique {n : ℕ} (hn : 3 ≤ n) {x : Row} (hx : IsPerm (n+1) x) :
    value n x = m n ↔ x = List.range (n+1) := by
  refine ⟨fun he => ?_, fun h => h.symm ▸ attained n⟩
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    rw [value_three, m_three] at he
    have hp := List.mem_permutations'.mpr hx
    exact (of_decide_eq_true (List.all_eq_true.mp small_check.2 x hp)).2 he
  · have h1 := (first_two (n := n) (by omega)).2.1
    obtain ⟨p, hp⟩ := card_eq_one.mp h1
    have hm : x ∈ fiber n 0 := mem_fiber.mpr ⟨hx, by simpa using he⟩
    have hs : List.range (n+1) ∈ fiber n 0 :=
      mem_fiber.mpr ⟨List.Perm.refl _, by simpa using attained n⟩
    rw [hp, mem_singleton] at hm hs
    exact hm.trans hs.symm

theorem rank_order {n i j : ℕ} {d e : ℤ} (hi : HasRank n i d) (hj : HasRank n j e)
    (h : i ≤ j) : d ≤ e := by
  by_contra! hlt
  have hsub : below (spectrum n) e ⊂ below (spectrum n) d := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hm, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm, hz'.trans hlt⟩
    · intro h'
      have := h' (mem_filter.mpr ⟨hj.1, hlt⟩)
      exact lt_irrefl e (mem_filter.mp this).2
  have := card_lt_card hsub
  have := hi.2
  have := hj.2
  omega

theorem rank_ge_fourteen {n r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r)
    {d : ℤ} (hd : HasRank n r d) : 14 ≤ d := by
  by_contra! hlt
  have hsub : below (spectrum n) d ⊂ below (spectrum n) 14 := by
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hm, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm, hz'.trans hlt⟩
    · intro h'
      have := h' (mem_filter.mpr ⟨hd.1, hlt⟩)
      exact lt_irrefl d (mem_filter.mp this).2
  have h := card_lt_card hsub
  rw [(first_two hn).1, show ({0,3} : Finset ℤ).card = 2 by decide] at h
  have := hd.2
  omega

/-- Each of the first r ranks exists at every order ≥ N and has the same
gap and multiplicity there. -/
def RanksFrom (N r : ℕ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ r → ∃ d : ℤ, ∃ c : ℕ, ∀ n ≥ N, HasRank n j d ∧ mult n d = c

private theorem stable_rank {n n' k r : ℕ} (hn : 4 ≤ n) (hk : 2*k ≤ n+1)
    (hn' : 4 ≤ n') (hk' : 2*k ≤ n'+1) {d : ℤ} (hd : d < Δ k) (hr : HasRank n r d) :
    HasRank n' r d ∧ mult n' d = mult n d := by
  have he : mult n' d = mult n d := (stability hn' hk' hd).trans (stability hn hk hd).symm
  refine ⟨⟨?_, ?_⟩, he⟩
  · rw [mem_spectrum, he, ← mem_spectrum]; exact hr.1
  · rw [stable_below hn' hk' hd.le, ← stable_below hn hk hd.le]
    exact hr.2

theorem sharp_ranks {r : ℕ} (hr : 3 ≤ r) :
    ∃ x : ℤ, ∃ k : ℕ, 3 ≤ k ∧ Δ (k-1) ≤ x ∧ x < Δ k ∧
      (∀ n ≥ 2*k-1, HasRank n r x) ∧ (∀ N, RanksFrom N r ↔ 2*k-1 ≤ N) := by
  obtain ⟨x, _, _, _, h⟩ := fixed_rank (show 0 < r by omega) le_rfl
  have hx := (h (2*r) (by omega) (by omega)).1
  obtain ⟨k, ⟨hk, hlow, hhigh⟩, _⟩ :=
    threshold_exists (rank_ge_fourteen (by omega) hr hx)
  let n₀ := 2*r+2*k
  have hx0 := (h n₀ (by unfold n₀; omega) (by unfold n₀; omega)).1
  have hn0 : 4 ≤ n₀ := by unfold n₀; omega
  have hk0 : 2*k ≤ n₀+1 := by unfold n₀; omega
  refine ⟨x, k, hk, hlow, hhigh, ?_, ?_⟩
  · intro n hn
    exact (stable_rank hn0 hk0 (by omega) (by omega) hhigh hx0).1
  intro N
  constructor
  · intro hN
    by_contra! hlt
    let d := Δ (k-1)
    have hd : d ∈ spectrum n₀ := by
      rw [mem_spectrum, stability hn0 hk0 (hlow.trans_lt hhigh), ← one_missing hk]
      omega
    let j := (below (spectrum n₀) d).card + 1
    have hj : HasRank n₀ j d := ⟨hd, rfl⟩
    have hjr : j ≤ r := by
      rw [← hx0.2]
      apply Nat.add_le_add_right
      apply card_le_card
      intro z hz
      obtain ⟨hm, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hm, hz'.trans_le hlow⟩
    obtain ⟨e, c', he⟩ := hN j (by unfold j; omega) hjr
    have he0 := he n₀ (by omega)
    have heq := le_antisymm (rank_order he0.1 hj le_rfl) (rank_order hj he0.1 le_rfl)
    subst e
    have hm := (he (2*k-2) (by omega)).2.trans he0.2.symm
    rw [stability hn0 hk0 (hlow.trans_lt hhigh), ← one_missing hk] at hm
    exact (Nat.lt_succ_self _).ne hm
  · intro hN j hj hjr
    obtain ⟨y, _, _, _, hy⟩ := fixed_rank (show 0 < j by omega) hjr
    have hy0 := (hy n₀ hn0 (by unfold n₀; omega)).1
    have hlt := (rank_order hy0 hx0 hjr).trans_lt hhigh
    exact ⟨y, mult n₀ y, fun n hn =>
      stable_rank hn0 hk0 (by omega) (by omega) hlt hy0⟩

/-!
## The first tie
The two finite lists below are computed by the kernel from permutations of [0,1,2,3,4].
Their order is enumeration order. The threshold and the two witnesses are independent
of enumeration order.
-/

def tailA : Row := [0,4,3,1,2]
def tailB : Row := [1,0,2,4,3]

/-- Evaluate the linear form using W₄,…,W₀. 128 is the increasing score. -/
def score5 (p : Row) : ℤ :=
  (idx p 0 : ℤ)*309 + idx p 1 * 76 + idx p 2 * 18 + idx p 3 * 4 + idx p 4 - 128

def edge5 (p : Row) := score5 p + (idx p 0 : ℤ)^2

theorem D_five : D 5 = score5 := by
  funext p
  norm_num [D, sum_range_succ, offset, score5]
  ring

theorem corrected_five : corrected 5 = edge5 := by
  funext p
  rw [corrected, D_five, edge5]

theorem delta_five : Δ 5 = 915 := by norm_num [delta_succ 4]

def lowRows (f : Row → ℤ) : List Row :=
  (List.range 5).permutations'.filter (fun p => decide (f p < 236))

def tieRows (f : Row → ℤ) : List Row :=
  (List.range 5).permutations'.filter (fun p => decide (f p = 236))

def lowList (z : ℤ) : List ℤ :=
  [0,z,58,86,95,14,130,144,153,20,136,178,181,3,61,103,109,31,205,219,225,34,208]

set_option maxHeartbeats 4000000 in
theorem five_table :
    (lowRows score5).map score5 = lowList 233 ∧
    (lowRows edge5).map edge5 = lowList 234 ∧
    tieRows score5 = [tailB,tailA] ∧ tieRows edge5 = [tailA] := by
  decide +kernel

theorem low_nodup : (lowList 233).Nodup ∧ (lowList 234).Nodup := by decide +kernel

theorem mem_lowRows {f : Row → ℤ} {p : Row} :
    p ∈ lowRows f ↔ IsPerm 5 p ∧ f p < 236 := by
  simp [lowRows, List.mem_permutations', IsPerm]

theorem tie_witnesses (f : Row → ℤ) : witnesses 5 f 236 = (tieRows f).toFinset := by
  ext p
  simp [witnesses, tieRows, IsPerm, List.mem_permutations']

theorem low_scores {f : Row → ℤ} {z : ℤ} (ht : (lowRows f).map f = lowList z) :
    below (scores 5 f) 236 = (lowList z).toFinset := by
  rw [← ht]
  ext d
  simp only [below, scores, mem_filter, mem_image, mem_perms, List.mem_toFinset,
    List.mem_map, mem_lowRows]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hd⟩
    exact ⟨p, ⟨hp, hd⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hd⟩, rfl⟩
    exact ⟨⟨p, hp, rfl⟩, hd⟩

theorem unique_low {f : Row → ℤ} (h : ((lowRows f).map f).Nodup)
    {d : ℤ} (hd : d < 236) (hp : 0 < (witnesses 5 f d).card) :
    (witnesses 5 f d).card = 1 := by
  obtain ⟨p, hpm⟩ := card_pos.mp hp
  refine card_eq_one.mpr ⟨p, ?_⟩
  ext q
  rw [mem_singleton]
  constructor
  · intro hqm
    simp only [witnesses, mem_filter, mem_perms] at hpm hqm
    exact List.inj_on_of_nodup_map h
      (mem_lowRows.mpr ⟨hqm.1, hqm.2.trans_lt hd⟩)
      (mem_lowRows.mpr ⟨hpm.1, hpm.2.trans_lt hd⟩) (hqm.2.trans hpm.2.symm)
  · rintro rfl
    exact hpm

theorem order_ge_nine {n : ℕ} (hn : 9 ≤ n) {d : ℤ} (hd : d ≤ 236) :
    mult n d = (witnesses 5 score5 d).card := by
  rw [← D_five]
  exact stability (by omega) (by omega) (by rw [delta_five]; omega)

theorem order_eight {d : ℤ} (hd : d ≤ 236) :
    mult 8 d = (witnesses 5 edge5 d).card := by
  rw [← corrected_five]
  exact boundary_count (k := 5) (by decide) (hd.trans (by norm_num))

theorem two_witnesses {n : ℕ} (hn : 9 ≤ n) :
    fiber n 236 = {pad (n-4) tailA, pad (n-4) tailB} := by
  rw [tail_theorem (k := 5) (by omega) (by omega) (by rw [delta_five]; decide),
    D_five, tie_witnesses, five_table.2.2.1, show n-5+1 = n-4 by omega]
  simp [Finset.pair_comm]

theorem one_witness_eight : fiber 8 236 = {pad 4 tailA} := by
  have h := boundary_theorem (k := 5) (d := 236) (by decide) (by norm_num)
  rw [corrected_five, tie_witnesses, five_table.2.2.2] at h
  simpa using h

/-- At every order n ≥ 9, exactly 23 distinct values are smaller, each occurs
once, and the next value m n + 236 occurs exactly twice. -/
theorem first_tie {n : ℕ} (hn : 9 ≤ n) :
    HasRank n 24 236 ∧ mult n 236 = 2 ∧
      ∀ d ∈ below (spectrum n) 236, mult n d = 1 := by
  have hc : mult n 236 = 2 := by
    rw [order_ge_nine hn le_rfl, tie_witnesses, five_table.2.2.1]
    decide +kernel
  have hb : below (spectrum n) 236 = (lowList 233).toFinset :=
    (below_eq (fun _ hd => order_ge_nine hn hd.le)).trans (low_scores five_table.1)
  refine ⟨⟨(mem_spectrum _ _).mpr (by omega), ?_⟩, hc, ?_⟩
  · rw [hb, List.toFinset_card_of_nodup low_nodup.1]
    rfl
  · intro d hd
    obtain ⟨hm, hl⟩ := mem_filter.mp hd
    have hp := (mem_spectrum _ _).mp hm
    rw [order_ge_nine hn hl.le] at hp ⊢
    exact unique_low (by rw [five_table.1]; exact low_nodup.1) hl hp

/-- At order eight the rank persists but the tie has disappeared. -/
theorem sharp_eight :
    HasRank 8 24 236 ∧ mult 8 236 = 1 ∧
      ∀ d ∈ below (spectrum 8) 236, mult 8 d = 1 := by
  have hc : mult 8 236 = 1 := by rw [mult, one_witness_eight, card_singleton]
  have hb : below (spectrum 8) 236 = (lowList 234).toFinset :=
    (below_eq (fun _ hd => order_eight hd.le)).trans (low_scores five_table.2.1)
  refine ⟨⟨(mem_spectrum _ _).mpr (by omega), ?_⟩, hc, ?_⟩
  · rw [hb, List.toFinset_card_of_nodup low_nodup.2]
    rfl
  · intro d hd
    obtain ⟨hm, hl⟩ := mem_filter.mp hd
    have hp := (mem_spectrum _ _).mp hm
    rw [order_eight hl.le] at hp ⊢
    exact unique_low (by rw [five_table.2.1]; exact low_nodup.2) hl hp

end A403329
