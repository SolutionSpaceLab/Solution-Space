/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Hudi He
-/
import A403329
import A403329Coverage

/-!
# The weight ratios in the coverage certificate

After the finite initial segment the same outward band applies at every
order. We work with the actual convolution weights of the permanent.
-/
namespace A403329.Coverage
open Finset

theorem weight_recurrence (n : ℕ) :
    2 * (W (n+3) - 4*W (n+2) + 2*W (n+1)) = m (n+3) := by
  have aux : conv m (tail (tail (tail m))) n =
      4 * conv m (tail (tail m)) n - 2 * conv m (tail m) n := by
    unfold conv
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [tail]
    rw [m_rec (n-i)]
    ring
  rw [W_step, W_step, W_step, conv_right m (tail m) (n+1),
    conv_right m (tail (tail m)) n, conv_right m (tail m) n, aux]
  simp only [tail, show (0:ℕ) + 1 + 1 = 2 from rfl, show (0:ℕ) + 1 = 1 from rfl, m_one, m_two]
  linarith [m_rec n]

theorem weight_formula (j : ℕ) :
    4 * W j = (2 - (j : ℤ)) * m j + (j+1 : ℤ) * m (j+1) := by
  have start : ∀ i : ℕ, i ≤ 2 →
      4 * W i = (2 - (i : ℤ)) * m i + (i+1 : ℤ) * m (i+1) := by
    intro i hi
    interval_cases i <;> norm_num [W, conv, sum_range_succ, m_rec 0]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 | 2 => exact start _ (by decide)
    | n+3 =>
      have a := ih (n+1) (by omega)
      have b := ih (n+2) (by omega)
      push_cast at a b ⊢
      rw [m_rec (n+1)]
      have h := weight_recurrence n
      rw [m_rec n] at b h ⊢
      linarith only [a,b,h]

private theorem tight (n : ℕ) (hn : 5 ≤ n) :
    34142 * m n ≤ 10000 * m (n+1) ∧ 10000 * m (n+1) ≤ 34143 * m n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [m_rec 3]
  | succ n hn ih =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    have recu := m_rec t
    rw [show 1 + t = t + 1 by omega] at ih ⊢
    constructor <;> linarith [m_pos (t+1)]

private theorem forms (n : ℕ) (hn : 1 ≤ n) :
    4 * W (n+1) = (3 * (n : ℤ) + 9) * m (n+1) - (2 * (n : ℤ) + 4) * m n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + t = t + 1 by omega, weight_formula, m_rec t]
  push_cast
  ring

theorem large_ratios (j : ℕ) (hj : 95 ≤ j) :
    3414 * W (j-1) ≤ 1000 * W j ∧ 1000 * W j ≤ 3450 * W (j-1) ∧
    (5000 ≤ j → 1000 * W j ≤ 3415 * W (j-1)) := by
  cases j with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one]
    obtain ⟨lo, hi⟩ := tight n (by omega)
    have f := forms n (by omega)
    have g := weight_formula n
    have a : (94:ℤ) ≤ n := by omega
    have h := mul_nonneg (sub_nonneg.mpr a) (m_pos n).le
    have h₁ := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hi)
    have h₂ := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr lo)
    refine ⟨?_, ?_, ?_⟩
    · linarith only [g,f,h₁,h,hi,m_pos n]
    · linarith only [g,f,h₂,h,lo,m_pos n]
    · intro h5000
      have b : (4999:ℤ) ≤ n := by omega
      linarith only [g,f,lo,h₂,mul_nonneg (sub_nonneg.mpr b) (m_pos n).le,m_pos n]

theorem final_band (j : ℕ) (hj : 95 ≤ j) : Bounds W j (341400000,345000000) := by
  have h := large_ratios j hj
  refine ⟨W_pos _, W_pos _, by decide, by decide, ?_, ?_⟩ <;>
    norm_num [scale] <;> linarith [h.1,h.2.1]

theorem doubling_band (j : ℕ) (hj : 5000 ≤ j) : Bounds W j (341400000,341500000) := by
  have h := large_ratios j (by omega)
  refine ⟨W_pos _, W_pos _, by decide, by decide, ?_, ?_⟩ <;>
    norm_num [scale] <;> linarith [h.1,h.2.2 hj]

/-- These hypotheses involve only finitely many lengths. A table may use the
    closed invariant family for both sides of the transition at length 165. -/
structure Table (layers : ℕ → Layer) (bands : ℕ → Cell) : Prop where
  seeds : Valid W 13 (layers 13)
  transfer : ∀ j, 13 ≤ j → j ≤ 165 →
    Covers (bands j) (layers j) (layers (min (j+1) 165))
  interval : ∀ j, 13 ≤ j → j ≤ 165 →
    ∃ c ∈ layers j normal, c.1 ≤ 0 ∧ 5 * grid ≤ c.2
  initial : ∀ j, 13 ≤ j → j < 95 → Bounds W j (bands j)
  final : ∀ j, 95 ≤ j → j ≤ 165 → bands j = (341400000,345000000)

variable {layers : ℕ → Layer} {bands : ℕ → Cell}

theorem Table.certificate (t : Table layers bands) : Certificate W layers bands := by
  refine ⟨t.seeds, t.transfer, t.interval, ?_⟩
  intro k hk
  by_cases h : k < 95
  · rw [min_eq_left (by omega : k ≤ 165)]
    exact t.initial k hk h
  · rw [t.final (min k 165) (by omega) (by omega)]
    exact final_band k (by omega)

theorem suffix_coverage (t : Table layers bands) (d : ℤ) (hd : 14265644 < d) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∃ xs, List.Perm xs (run 0 k) ∧ loss W xs = d := by
  apply eventual t.certificate _ d hd
  intro j _
  exact le_trans (delta_bound j).le (delta_le_W j)

end A403329.Coverage
