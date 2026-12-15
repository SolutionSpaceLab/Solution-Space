/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Hudi He
-/
import A403329Ratios

/-!
# Matrix consequences of the finite interval checks

The length-independent implication is checked in Lean. The specific
certificate tables and 13-label enumeration are separate finite inputs.
-/
namespace A403329.Coverage
open Finset

private theorem from_offset (p : Row) (c : ℤ) :
    loss W (p.map (fun x : ℕ => (x : ℤ) - c)) =
    ∑ i ∈ range p.length, (offset p i - c) * W (p.length-1-i) := by
  induction p generalizing c with
  | nil => simp [loss]
  | cons a xs ih =>
    rw [List.map_cons, loss, List.length_map, List.map_map,
      show (fun x : ℤ => x - 1) ∘ (fun x : ℕ => (x : ℤ) - c) =
        (fun x : ℕ => (x : ℤ) - (c+1)) from by funext x; simp; ring,
      ih, List.length_cons, sum_range_succ', add_comm]
    rw [Nat.add_sub_cancel, Nat.sub_zero]
    have hzero : offset (a :: xs) 0 = a := by simp [offset, idx]
    rw [hzero]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have h : idx (a :: xs) (i+1) = idx xs i := by simp [idx]
    rw [offset, offset, h, show xs.length - (i+1) = xs.length - 1 - i by omega]
    push_cast
    ring

theorem to_suffix {xs : List ℤ} {k : ℕ} (hp : xs.Perm (run 0 k)) :
    IsPerm k (xs.map Int.toNat) ∧ D k (xs.map Int.toNat) = loss W xs := by
  have h : IsPerm k (xs.map Int.toNat) := by
    simpa [IsPerm, run, Function.comp_def] using hp.map Int.toNat
  refine ⟨h, ?_⟩
  have eq : (xs.map Int.toNat).map (fun x : ℕ => (x : ℤ) - 0) = xs := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    have hh := hp.mem_iff.mp hx
    simp only [run, List.mem_map] at hh
    obtain ⟨i, _, rfl⟩ := hh
    simp
  have h0 := from_offset (xs.map Int.toNat) 0
  rw [eq, h.len] at h0
  simpa [D] using h0.symm

variable {layers : ℕ → Layer} {bands : ℕ → Cell}

theorem matrix_window (t : Table layers bands) {n k : ℕ}
    (hk : 13 ≤ k) (hn : 2*k ≤ n+1)
    {d : ℤ} (hd : 14265645 ≤ d) (ht : d ≤ 14265645 + 5 * W (k-1)) :
    ∃ x, IsPerm (n+1) x ∧ value n x = m n + d := by
  obtain ⟨xs, hx, hl⟩ := window t.certificate k hk d hd ht
  obtain ⟨hp, he⟩ := to_suffix hx
  let p := xs.map Int.toNat
  refine ⟨pad (n-k+1) p, ?_, ?_⟩
  · rw [show n+1 = n-k+1+k by omega]
    exact hp.pad (n-k+1)
  · have h : gap n (pad (n-k+1) p) = d := by
      have htail := linear_tail hp (n-k) (by omega)
      rw [Nat.sub_add_cancel (by omega : k ≤ n)] at htail
      exact htail.trans (he.trans hl)
    unfold gap at h
    linarith

theorem permanent_eventually (t : Table layers bands) (d : ℤ) (hd : 14265644 < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x, IsPerm (n+1) x ∧ value n x = m n + d := by
  let k := d.toNat + 13
  have h : 13 ≤ k := by unfold k; omega
  refine ⟨2*k-1, ?_⟩
  intro n hn
  apply matrix_window t h (by omega) (by omega)
  have hW := le_trans (delta_bound (k-1)).le (delta_le_W (k-1))
  unfold k at *
  omega

theorem delta_thirteen : Δ 13 = 34546160 := by
  rw [delta_succ 12]
  have a := weight_formula 12
  have b := weight_formula 13
  have recu := fun i => m_rec i
  norm_num at a b
  linarith only [a, b, m_one, m_two, recu 0, recu 1, recu 2, recu 3,
    recu 4, recu 5, recu 6, recu 7, recu 8, recu 9, recu 10, recu 11]

/-- With the finite 13-label absence test and the interval certificate,
    G is absent at every order from 25 on and is the last stable gap. -/
theorem last_missing (t : Table layers bands) (absent : count 13 14265644 = 0) :
    (∀ n : ℕ, 25 ≤ n → mult n 14265644 = 0) ∧
    (∀ d : ℤ, 14265644 < d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < mult n d) := by
  constructor
  · intro n hn
    exact (stability (n := n) (by omega) (by omega)
      (by rw [delta_thirteen]; decide : (14265644 : ℤ) < Δ 13)).trans absent
  · intro d hd
    obtain ⟨N, h⟩ := permanent_eventually t d hd
    refine ⟨N, ?_⟩
    intro n hn
    obtain ⟨x, hx⟩ := h n hn
    exact card_pos.mpr ⟨x, mem_fiber.mpr hx⟩

end A403329.Coverage
