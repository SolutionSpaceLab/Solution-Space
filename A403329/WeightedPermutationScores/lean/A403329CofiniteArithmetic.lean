import A403329CofiniteCore
import Mathlib.Algebra.BigOperators.Intervals

namespace A403329Cofinite
open A403329 Finset
variable {w : Weight} {n : ℕ}

def sigma (n : ℕ) (x : Row) (j : ℕ) := n-1-idx x (n-1-j)

theorem sigma_perm {x : Row} (hx : IsPerm n x) :
    Set.BijOn (sigma n x) (range n : Finset ℕ) (range n : Finset ℕ) := by
  have hi : Set.InjOn (sigma n x) (range n : Finset ℕ) := by
    intro i hi j hj h
    replace hi := mem_range.mp hi
    replace hj := mem_range.mp hj
    have u : n-1-i < n := by omega
    have v : n-1-j < n := by omega
    have := hx.lt u
    have := hx.lt v
    unfold sigma at h
    have e := hx.inj u v (by omega)
    omega
  have hm : (range n).image (sigma n x) ⊆ range n := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    unfold sigma
    exact mem_range.mpr (by omega)
  have he : (range n).image (sigma n x) = range n :=
    eq_of_subset_of_card_le hm (by rw [card_image_iff.mpr hi])
  refine ⟨fun i h => hm (mem_image_of_mem _ h),hi,?_⟩
  exact fun j hj => mem_image.mp (he.symm ▸ hj : j ∈ (range n).image (sigma n x))

def anchor (w : Weight) (n : ℕ) : ℤ := ∑ j ∈ range n, (j : ℤ) * base w j
def dot (w : Weight) (n : ℕ) (x : Row) : ℤ :=
  ∑ j ∈ range n, (sigma n x j : ℤ) * base w j

theorem reverse_score (w : Weight) {x : Row} (hx : IsPerm n x) :
    score w n x = anchor w n - dot w n x := by
  rw [← normalize w hx, score, ← sum_range_reflect _ n, anchor, dot, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have := hx.lt (show n-1-i < n by omega)
  rw [show n-1-(n-1-i) = i by omega, ← sub_mul,
    show offset x (n-1-i) = (i : ℤ) - sigma n x i by unfold offset sigma; omega]

/-- gcd of b₁ through bₙ. -/
def pg (w : Weight) : ℕ → ℕ
  | 0 => 0
  | k+1 => Int.gcd (pg w k) (base w (k+1))

theorem dvd_pg (g : ℤ) (w : Weight) (n : ℕ) :
    g ∣ (pg w n : ℤ) ↔ ∀ i, i ≤ n → g ∣ base w i := by
  induction n with
  | zero => simp [pg, base]
  | succ n ih =>
    rw [pg]
    constructor
    · intro h i hi
      rcases Nat.eq_or_lt_of_le hi with rfl|hi
      · exact h.trans Int.gcd_dvd_right
      exact ih.mp (h.trans Int.gcd_dvd_left) i (by omega)
    intro h
    exact Int.dvd_coe_gcd (ih.mpr (fun i hi => h i (by omega))) (h _ le_rfl)

theorem pg_bezout (w : Weight) (n : ℕ) :
    ∃ c : ℕ → ℤ, (∑ i ∈ range n, c (i+1) * base w (i+1)) = (pg w n : ℤ) := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp [pg]⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    let a := Int.gcdA (pg w n) (base w (n+1))
    let b := Int.gcdB (pg w n) (base w (n+1))
    refine ⟨fun i => if i = n+1 then b else c i * a, ?_⟩
    simp only [sum_range_succ, if_true]
    rw [pg, Int.gcd_eq_gcd_ab]
    have e : ∑ i ∈ range n, (if i+1 = n+1 then b else c (i+1)*a) * base w (i+1) =
        (∑ i ∈ range n, c (i+1) * base w (i+1)) * a := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [if_neg (by have := mem_range.mp hi; omega)]
      ring
    rw [e, hc]
    dsimp [a,b]
    ring

theorem pg_stable (hw : StrictMono w) :
    ∃ k, 0 < k ∧ ∀ n, k ≤ n → pg w n = pg w k := by
  classical
  have he : ∃ g, ∃ k, 0 < k ∧ pg w k = g := ⟨_,1,by decide,rfl⟩
  obtain ⟨k,hk,e⟩ := Nat.find_spec he
  have hp : 0 < pg w k := by
    have h := (dvd_pg (pg w k) w k).mp dvd_rfl 1 hk
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_dvd_iff] at h
    exact (sub_pos.mpr (hw (by decide : 0 < 1))).ne' h
  refine ⟨k,hk, fun n hn => le_antisymm ?_ ?_⟩
  · apply Nat.le_of_dvd hp
    exact Int.natCast_dvd_natCast.mp ((dvd_pg _ w k).mpr fun i hi =>
      (dvd_pg (pg w n) w n).mp dvd_rfl i (hi.trans hn))
  rw [e]
  exact Nat.find_min' he ⟨n,hk.trans_le hn,rfl⟩

def Bezout (w : Weight) (j : ℕ) (c : ℕ → ℤ) :=
  (∑ i ∈ range j, c (i+1) * base w (i+1)) = 1

theorem primitive_iff (hw : StrictMono w) :
    Primitive w ↔ ∃ j, 0 < j ∧ ∃ c, Bezout w j c := by
  constructor
  · intro hp
    obtain ⟨k,hk,he⟩ := pg_stable hw
    have hg := hp (pg w k) ((common_base w _).mpr (fun i => by
      rw [← he (k+i) (by omega)]
      exact (dvd_pg _ w (k+i)).mp dvd_rfl i (by omega)))
    obtain ⟨c,hc⟩ := pg_bezout w k
    exact ⟨k,hk,c,by simpa [Bezout,hg] using hc⟩
  rintro ⟨j,_,c,hc⟩ g hg
  have hb := (common_base w _).mp hg
  have hd : (g : ℤ) ∣ 1 := by
    rw [← show (∑ i ∈ range j, c (i+1) * base w (i+1)) = 1 from hc]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (hb _) _
  have := Int.eq_one_of_dvd_one (by omega) hd
  omega

/-- Matrix order N and label count k are separate. -/
theorem matrix_window {N k : ℕ} (hN : 4 ≤ N) (hk : 2*k ≤ N+1) (hk' : 0 < k)
    {d u : ℤ} (hd : d < Δ k) (hu : u ≤ d) (hn : k ≤ n) :
    mult N u = mass W n u := by
  rw [stability hN hk (hu.trans_lt hd), stable W_mono hk' (d := d) _ hu hn]
  · rfl
  intro j hj
  have := hd.trans_le (delta_mono.monotone hj)
  cases j with
  | zero => omega
  | succ j => exact this

end A403329Cofinite
