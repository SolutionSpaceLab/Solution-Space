import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# A403325 — maximum signed determinant of a Hessenberg–Toeplitz matrix

Lean 4.19.0 and Mathlib v4.19.0. From a matching Mathlib project, run

    lake env lean -DwarningAsError=true A403325.lean

The construction and the strict inequality refer to ordinary matrix determinants.
See `attained` for existence and `unique_maximum` for necessity and sufficiency.
Both refer to `solution`, the coefficient formula, and to `Legal`, which says
that b and the first n entries of the row are distinct integers in 1,...,n+1.
Only these n entries matter. `order_ten` gives the exceptional optimizer.

The original problem and the observation for orders 11 through 16 are due to
Stefano Spezia and Fatih Sik, respectively. The formula was conjectured by
Devin Liu. The proof and Lean formalization were developed with OpenAI Codex.

* https://oeis.org/history/view?seq=A403325&v=25
* https://doi.org/10.5281/zenodo.25125745

The interval and polynomial certificates are recomputed below by native_decide.
Consequently the extremal theorem depends on Lean.ofReduceBool. The formula
for the specified matrix is proved by formal power series algebra alone.
No external certificate files are required.
-/

noncomputable section
namespace A403325
open PowerSeries Finset

/-! ## Expansion of actual determinants and the inverse formal series -/

abbrev Series := PowerSeries ℚ
abbrev atQ (k : ℕ) := coeff ℚ k

/-- Entries are rational so we can divide a determinant by (n+1)^n. -/
def ht (b : ℚ) (a : ℕ → ℚ) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if i.val ≤ j.val then a (j.val - i.val)
    else if i.val = j.val+1 then b else 0

def det (b : ℚ) (a : ℕ → ℚ) (n : ℕ) := (ht b a n).det

theorem minor (b : ℚ) (a : ℕ → ℚ) (n : ℕ) (i : Fin (n+1)) :
    ((ht b a (n+1)).submatrix Fin.succ i.succAbove).det =
    b ^ i.val * det b a (n-i.val) := by
  induction n with
  | zero =>
    have : i = 0 := Fin.ext (by simp)
    subst i
    simp [det]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h : (ht b a (n+2)).submatrix Fin.succ Fin.succ = ht b a (n+1) := by
        ext i j
        simp [ht]
      rw [Fin.succAbove_zero, h]
      simp [det]
    | succ i =>
      let M := (ht b a (n+2)).submatrix Fin.succ i.succ.succAbove
      have hz : i.succ.succAbove 0 = 0 := by
        exact Fin.succ_succAbove_zero _
      have h : M.submatrix Fin.succ Fin.succ =
          (ht b a (n+1)).submatrix Fin.succ i.succAbove := by
        ext x y
        simp [M, ht, Fin.succ_succAbove_succ]
      change M.det = _
      rw [Matrix.det_succ_column_zero, sum_eq_single_of_mem 0 (mem_univ _)]
      · rw [Fin.succAbove_zero, h, ih, show M 0 0 = b by simp [M, hz, ht]]
        simp [pow_succ', mul_assoc]
      · intro x _ hx
        have hx' : x.val ≠ 0 := fun he => hx (Fin.ext he)
        have : M x 0 = 0 := by simp [M, ht, hz, hx']
        simp [this]

theorem det_step (b : ℚ) (a : ℕ → ℚ) (n : ℕ) :
    det b a (n+1) = ∑ i ∈ range (n+1), (-b)^i * a i * det b a (n-i) := by
  unfold det
  rw [Matrix.det_succ_row_zero, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [minor, show ht b a (n+1) 0 i = a i.val by simp [ht]]
  rw [show -b = -1*b by ring, mul_pow]
  unfold det
  ring

def ker (a : ℕ → ℚ) : Series := PowerSeries.mk a * X
def gen (a : ℕ → ℚ) : Series := (1 - ker a)⁻¹

lemma gen_id (a : ℕ → ℚ) : (1-ker a)*gen a = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [ker])

lemma gen_eq (a : ℕ → ℚ) : gen a = 1 + ker a * gen a := by
  have h := gen_id a
  rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at h

lemma conv (A B : Series) (n : ℕ) :
    atQ n (A*B) = ∑ i ∈ range (n+1), atQ i A * atQ (n-i) B := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => atQ i A * atQ j B) n

lemma kern_mul (a : ℕ → ℚ) (G : Series) (n : ℕ) :
    atQ (n+1) (ker a * G) = ∑ i ∈ range (n+1), a i * atQ (n-i) G := by
  rw [ker, mul_right_comm, ← pow_one (X : Series), PowerSeries.coeff_mul_X_pow, conv]
  simp [atQ]

@[simp] lemma gen_zero (a : ℕ → ℚ) : atQ 0 (gen a) = 1 := by
  rw [gen_eq a]
  simp [atQ, ker, mul_right_comm _ X, coeff_zero_eq_constantCoeff]

lemma gen_step (a : ℕ → ℚ) (n : ℕ) :
    atQ (n+1) (gen a) = ∑ i ∈ range (n+1), a i * atQ (n-i) (gen a) := by
  conv_lhs => rw [gen_eq a, map_add, kern_mul]
  simp [atQ]

theorem determinant (b : ℚ) (a : ℕ → ℚ) (n : ℕ) :
    det b a n = atQ n (gen fun i => (-b)^i * a i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [det]
    | succ n =>
      rw [det_step, gen_step]
      refine sum_congr rfl fun i _ => ?_
      rw [ih (n-i) (by omega)]

/-! ## A sufficient condition for ordering the weights in the difference of two series -/

def gap (d : ℚ) (B : Series) : Series := B - C ℚ (d^2) * (B * X^2)

lemma gap_eq (d : ℚ) (B : Series) (k : ℕ) :
    atQ (k+2) (gap d B) = atQ (k+2) B - d^2 * atQ k B := by
  rw [gap, map_sub, coeff_C_mul, coeff_mul_X_pow]

structure Good (n : ℕ) (q d : ℚ) (B : Series) : Prop where
  start : atQ 0 B = 1
  first : 1-q ≤ atQ 1 B
  second : -3*q ≤ atQ 2 B - d^2
  later : ∀ k, k+3 ≤ n → 3*q < atQ (k+3) B - d^2 * atQ (k+1) B

structure Safe (n : ℕ) (q : ℚ) (a : ℕ → ℚ) : Prop where
  first : 4*q ≤ a 0
  nonneg : ∀ k, k ≤ n → 0 ≤ atQ k (gen a)

lemma g_one (a : ℕ → ℚ) : atQ 1 (gen a) = a 0 := by
  rw [gen_step a 0]
  simp

lemma pos_gap {n : ℕ} {q d : ℚ} {B : Series} {a : ℕ → ℚ}
    (hq : 0 < q) (hs : q < 1/4) (hb : Good n q d B)
    (ha : Safe n q a) (hu : ∀ i, i < n → a i ≤ 1)
    (k : ℕ) (hk : k+2 ≤ n) :
    d^2 * atQ k (B*gen a) < atQ (k+2) (B*gen a) := by
  have h0 : atQ 0 (gap d B) = 1 := by
    rw [gap, map_sub, coeff_C_mul, coeff_mul_X_pow', if_neg (by decide), hb.start]
    ring
  have h1 : 1-q ≤ atQ 1 (gap d B) := by
    rw [gap, map_sub, coeff_C_mul, coeff_mul_X_pow', if_neg (by decide), mul_zero, sub_zero]
    exact hb.first
  have h2 : -3*q ≤ atQ 2 (gap d B) := by
    rw [gap_eq d B 0, hb.start, mul_one]
    exact hb.second
  have he : gap d (B * gen a) = gap d B * gen a := by unfold gap; ring
  rw [← sub_pos, ← gap_eq, he, conv, sum_range_succ', sum_range_succ', sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right, h0, one_mul]
  have t := ha.nonneg (k+2) hk
  have u := mul_nonneg (show 0 ≤ atQ 1 (gap d B) by linarith) (ha.nonneg (k+1) (by omega))
  cases k with
  | zero =>
    change 0 < (∑ i ∈ range 0, atQ (i+3) (gap d B) * atQ (0-(i+1)) (gen a)) + atQ 2 (gap d B)*atQ 0 (gen a) + atQ 1 (gap d B)*atQ 1 (gen a) + atQ 2 (gen a)
    rw [sum_range_zero, gen_zero, g_one, mul_one, zero_add]
    change 0 ≤ atQ 2 (gen a) at t
    have v := mul_le_mul h1 ha.first (by positivity) (by linarith)
    nlinarith [mul_pos hq (show 0 < 1-4*q by linarith)]
  | succ k =>
    have v : 3*q * atQ (k+1) (gen a) <
        ∑ i ∈ range (k+1), atQ (i+3) (gap d B) * atQ (k-i) (gen a) := by
      rw [gen_step, mul_sum]
      apply sum_lt_sum
      · intro i hi
        have hi' := mem_range.mp hi
        have hc := hb.later i (by omega)
        have hw : 3*q * a i ≤ atQ (i+3) (gap d B) := by
          rw [gap_eq d B (i+1)]
          exact (mul_le_of_le_one_right (by positivity) (hu i (by omega))).trans hc.le
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hw (ha.nonneg _ (by omega))
      · refine ⟨k, mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_self, gen_zero, mul_one, mul_one, gap_eq d B (k+1)]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hu k (by omega)))
          (hb.later k (by omega))
    have w := mul_le_mul_of_nonneg_right h2 (ha.nonneg (k+1) (by omega))
    change 0 < (∑ i ∈ range (k+1), atQ (i+3) (gap d B) * atQ (k+1-(i+1)) (gen a)) +
      atQ 2 (gap d B)*atQ (k+1) (gen a) + atQ 1 (gap d B)*atQ (k+2) (gen a) +
      atQ (k+1+2) (gen a)
    simp only [Nat.add_sub_add_right]
    linarith

/-! ## The omitted digit, legal permutations, and strict rearrangement -/

/-- Read the unused digits alternately from the high and low ends,
    omitting the digit b = n+1-j. Only indices i < n matter. -/
def zig (n j i : ℕ) : ℕ :=
  if i%2 = 0 then n+1-i/2-(if j ≤ i/2 then 1 else 0) else i/2+1

structure Legal (n b : ℕ) (a : ℕ → ℕ) : Prop where
  bpos : 1 ≤ b
  bmax : b ≤ n+1
  pos : ∀ i, i < n → 1 ≤ a i
  upper : ∀ i, i < n → a i ≤ n+1
  skip : ∀ i, i < n → a i ≠ b
  inj : ∀ i k, i < n → k < n → a i = a k → i = k

theorem legal_zig {n j : ℕ} (hn : 10 ≤ n) (hj : j ≤ 2) :
    Legal n (n+1-j) (zig n j) := by
  constructor
  · omega
  · omega
  · intro i hi; unfold zig; split_ifs <;> omega
  · intro i hi; unfold zig; split_ifs <;> omega
  · intro i hi; unfold zig; split_ifs <;> omega
  · intro i k hi hk; unfold zig; split_ifs <;> omega

lemma Legal.perm {n b : ℕ} {a c : ℕ → ℕ} (ha : Legal n b a) (hc : Legal n b c) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, a i.val = c (σ i).val := by
  let f : Fin (n+1) → Fin (n+1) := fun i =>
    ⟨(if i.val < n then c i.val else b)-1, by
      split_ifs with h
      · have := hc.upper _ h; omega
      · have := hc.bmax; omega⟩
  have hf : Function.Injective f := by
    intro x y he
    have e := congrArg Fin.val he
    dsimp [f] at e
    apply Fin.ext
    have hb := hc.bpos
    split_ifs at e with hx hy hy
    · exact hc.inj _ _ hx hy (by have := hc.pos _ hx; have := hc.pos _ hy; omega)
    · have := hc.pos _ hx
      have := hc.skip _ hx
      omega
    · have := hc.pos _ hy
      have := hc.skip _ hy
      omega
    · omega
  have sur := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf,rfl⟩ |>.2
  have ex (i : Fin n) : ∃ k : Fin n, a i.val = c k.val := by
    have hi := ha.pos _ i.isLt
    obtain ⟨k,hk⟩ := sur ⟨a i.val - 1, by have := ha.upper _ i.isLt; omega⟩
    have e := congrArg Fin.val hk
    dsimp [f] at e
    split_ifs at e with h
    · exact ⟨⟨k.val,h⟩, by dsimp; have := hc.pos _ h; omega⟩
    · have := ha.skip _ i.isLt
      have := ha.bpos
      omega
  choose σ hσ using ex
  have hi : Function.Injective σ := by
    intro i k e
    apply Fin.ext
    exact ha.inj _ _ i.isLt k.isLt (by rw [hσ i,hσ k,e])
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hi,rfl⟩), hσ⟩

lemma strict_sum {n : ℕ} (w a : Fin n → ℚ) (σ : Equiv.Perm (Fin n))
    (h : ∀ i k, a i < a k → w i < w k) (hi : Function.Injective a)
    (hm : ∃ i, σ i ≠ i) :
    ∑ i, w i * a (σ i) < ∑ i, w i * a i := by
  have hw : Monovary w a := fun i k l => (h i k l).le
  apply hw.sum_mul_comp_perm_lt_sum_mul_iff.mpr
  intro he
  let s := univ.filter fun i => σ i ≠ i
  have hs (i) : i ∈ s ↔ σ i ≠ i := by simp [s]
  obtain ⟨x,hx⟩ := hm
  obtain ⟨i,hi',maxi⟩ := exists_max_image s a ⟨x,(hs x).mpr hx⟩
  have ne := (hs i).mp hi'
  have ne' : σ.symm i ≠ i := by
    intro eq
    apply ne
    exact (congrArg σ eq).symm.trans (σ.apply_symm_apply i)
  have le := maxi (σ i) ((hs _).mpr (σ.injective.ne ne))
  have le' := maxi (σ.symm i) ((hs _).mpr (by rw [σ.apply_symm_apply]; exact Ne.symm ne'))
  have m := @he i (σ.symm i) (by
    simp only [Function.comp_apply, σ.apply_symm_apply]
    exact lt_of_le_of_ne le (hi.ne ne))
  exact (h _ _ (lt_of_le_of_ne le' (hi.ne ne'))).not_le m

def weight (n : ℕ) (d : ℚ) (J : Series) (i : ℕ) :=
  (-d)^i * atQ (n-1-i) J

lemma by_two {f : ℕ → ℚ} {n : ℕ}
    (step : ∀ i, i+2 < n → f (i+2) < f i) (x y : ℕ) (hy : y < n)
    (hlt : x < y) (he : x%2 = y%2) : f y < f x := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have st := step (y-2) (by omega)
    rw [show y-2+2 = y by omega] at st
    by_cases h : y-2 = x
    · rwa [h] at st
    · exact st.trans (ih (y-2) (by omega) (by omega) (by omega) (by omega))

lemma zig_order {n j : ℕ} {d : ℚ} {J : Series} (hd : 0 < d)
    (pos : ∀ k, k < n → 0 < atQ k J)
    (step : ∀ k, k+2 < n → d^2 * atQ k J < atQ (k+2) J)
    (x y : Fin n) (hx : zig n j x < zig n j y) :
    weight n d J x < weight n d J y := by
  let f (i : ℕ) := d^i * atQ (n-1-i) J
  have good (i : Fin n) : 0 < f i := mul_pos (pow_pos hd _) (pos _ (by omega))
  have down (i : ℕ) (hi : i+2 < n) : f (i+2) < f i := by
    have h := step (n-1-(i+2)) (by omega)
    rw [show n-1-(i+2)+2 = n-1-i by omega] at h
    unfold f
    rw [pow_add,mul_assoc]
    exact mul_lt_mul_of_pos_left h (pow_pos hd _)
  have sign (i : ℕ) : weight n d J i = if i%2 = 0 then f i else -f i := by
    unfold weight f
    split_ifs with h
    · rw [(show Even i from ⟨i/2, by omega⟩).neg_pow]
    · rw [(show Odd i from ⟨i/2, by omega⟩).neg_pow, neg_mul]
  rw [sign, sign]
  unfold zig at hx
  split_ifs with h1 h2 h2
  · apply by_two down _ _ x.isLt _ _ <;> split_ifs at hx <;> omega
  · split_ifs at hx <;> omega
  · exact (neg_neg_of_pos (good x)).trans (good y)
  · apply neg_lt_neg
    apply by_two down _ _ y.isLt _ _ <;> split_ifs at hx <;> omega

/-! ## Normalization and the exact identity comparing a row with the alternating row -/

def code (d q : ℚ) (a : ℕ → ℕ) (i : ℕ) := (-d)^i * (a i * q)

def value (n b : ℕ) (a : ℕ → ℕ) : ℚ := det b (fun i => a i) n

theorem scaled (n b : ℕ) (a : ℕ → ℕ) (q : ℚ) :
    atQ n (gen (code (b*q) q a)) = q^n * value n b a := by
  have eq : ht (b*q) (fun i => a i * q) n =
      q • ht (b : ℚ) (fun i => a i) n := by
    ext i j
    simp only [ht, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  unfold code
  rw [← determinant, det, eq, Matrix.det_smul, Fintype.card_fin]
  rfl

lemma difference (n : ℕ) (d q : ℚ) (a c : ℕ → ℕ) :
    let B := gen (code d q c)
    let G := gen (code d q a)
    atQ (n+1) B - atQ (n+1) G =
      ((∑ i : Fin (n+1), weight (n+1) d (B*G) i * (c i : ℚ)) -
       (∑ i : Fin (n+1), weight (n+1) d (B*G) i * (a i : ℚ))) * q := by
  intro B G
  have he : B-G = ker (code d q c) * (B*G) - ker (code d q a) * (B*G) := by
    have hB : (1-ker (code d q c))*B = 1 := gen_id _
    have hG : (1-ker (code d q a))*G = 1 := gen_id _
    linear_combination G * hB - B * hG
  rw [← map_sub, he, map_sub, kern_mul, kern_mul, ← sum_sub_distrib,
    ← sum_sub_distrib, sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  unfold weight code
  rw [Nat.add_sub_cancel]
  ring

lemma strict_compare {n b j : ℕ} {a : ℕ → ℕ} {q d : ℚ}
    (hn : 10 ≤ n) (hj : j ≤ 2) (hb : b = n+1-j) (ha : Legal n b a)
    (hq : 0 < q) (hs : q < 1/4) (hd : 0 < d)
    (good : Good n q d (gen (code d q (zig n j))))
    (safe : Safe n q (code d q a))
    (hu : ∀ i, i < n → code d q a i ≤ 1)
    (ne : ∃ i, i < n ∧ a i ≠ zig n j i) :
    atQ n (gen (code d q a)) < atQ n (gen (code d q (zig n j))) := by
  subst b
  cases n with
  | zero => omega
  | succ n =>
    let B := gen (code d q (zig (n+1) j))
    let G := gen (code d q a)
    let J := B*G
    have hstep (k) (hk : k+2 < n+1) : d^2 * atQ k J < atQ (k+2) J :=
      pos_gap hq hs good safe hu k hk.le
    have hpos (k) (hk : k < n+1) : 0 < atQ k J := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [J, B,G, conv]
        | 1 =>
          rw [show J = B*G from rfl, conv]
          simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self]
          change 0 < atQ 0 B * atQ 1 G + atQ 1 B * atQ 0 G
          have h1 := good.first
          change _ ≤ atQ 1 B at h1
          have h2 : 0 ≤ atQ 1 G := safe.nonneg 1 (by omega)
          rw [show atQ 0 B = 1 from gen_zero _,show atQ 0 G = 1 from gen_zero _]
          linarith
        | k+2 => exact lt_trans (mul_pos (pow_pos hd 2) (ih k (by omega) (by omega))) (hstep k hk)
    have hz := legal_zig hn hj
    obtain ⟨σ,hσ⟩ := ha.perm hz
    let f (i : Fin (n+1)) : ℚ := zig (n+1) j i
    have hinj : Function.Injective f := by
      intro i k he
      apply Fin.ext
      exact hz.inj _ _ i.isLt k.isLt (Nat.cast_injective he)
    have hm : ∃ i, σ i ≠ i := by
      obtain ⟨i,hi,he⟩ := ne
      refine ⟨⟨i,hi⟩, fun h => he ?_⟩
      simpa only [h] using hσ ⟨i,hi⟩
    have h := strict_sum (fun i : Fin (n+1) => weight (n+1) d J i) f σ
      (fun x y e => zig_order hd hpos hstep x y (Nat.cast_lt.mp e)) hinj hm
    rw [← sub_pos, difference]
    apply mul_pos _ hq
    apply sub_pos.mpr
    simp_rw [hσ]
    exact h

/-! ## An absolute bound for smaller subdiagonal entries, allowing changes of sign -/

/-- Upper envelope for absolute determinants. -/
def fib (d : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k+3 => fib d (k+2) + d^2 * fib d (k+1)

lemma fib_pos (d : ℚ) (k : ℕ) : 0 < fib d k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => simp [fib]
    | k+3 =>
      rw [fib]
      exact add_pos_of_pos_of_nonneg (ih _ (by omega))
        (mul_nonneg (sq_nonneg _) (ih _ (by omega)).le)

lemma fib_mono {d e : ℚ} (hd : 0 ≤ d) (he : d ≤ e) (k : ℕ) :
    fib d k ≤ fib e k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => simp [fib]
    | k+3 =>
      rw [fib,fib]
      exact add_le_add (ih _ (by omega)) (mul_le_mul (by nlinarith) (ih _ (by omega))
        (fib_pos _ _).le (sq_nonneg _))

def parts (d : ℚ) (B : Series) (s : ℚ) (k : ℕ) :=
  ∑ i ∈ range (k+1), max 0 (s * (-d)^i * atQ (k-i) B)

lemma parts_step {d : ℚ} (hd : 0 ≤ d) (B : Series) (s : ℚ) (k : ℕ) :
    parts d B s (k+1) = max 0 (s * atQ (k+1) B) + d * parts d B (-s) k := by
  unfold parts
  rw [sum_range_succ', mul_sum,add_comm]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_add_right]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_max_of_nonneg _ _ hd, mul_zero, pow_succ]
  ring_nf

lemma parts_bound {d : ℚ} {a : ℕ → ℚ} {n : ℕ}
    (ha : ∀ i, i < n → ∃ u : ℚ, 0 ≤ u ∧ u ≤ 1 ∧ a i = (-d)^i * u)
    (k : ℕ) (hk : k < n) (s : ℚ) :
    s * atQ (k+1) (gen a) ≤ parts d (gen a) s k := by
  rw [gen_step,mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨u,h0,h1,he⟩ := ha i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hk)
  rw [he, show s * ((-d)^i * u * atQ (k-i) (gen a)) =
    s * (-d)^i * atQ (k-i) (gen a) * u by ring]
  rcases le_total 0 (s * (-d)^i * atQ (k-i) (gen a)) with h|h
  · exact (mul_le_of_le_one_right h h1).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h h0).trans (le_max_left _ _)

lemma coarse {d : ℚ} {a : ℕ → ℚ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (n : ℕ)
    (ha : ∀ i, i < n → ∃ u : ℚ, 0 ≤ u ∧ u ≤ 1 ∧ a i = (-d)^i * u) :
    |atQ n (gen a)| ≤ fib d n := by
  let P := parts d (gen a) 1
  let M := parts d (gen a) (-1)
  have aux (k : ℕ) (hk : k ≤ n) :
      P k ≤ fib d (k+1) ∧ M k ≤ fib d (k+1) ∧
      P k + M k ≤ fib d (k+1) + (if k=0 then 0 else d * fib d k) := by
    induction k with
    | zero => norm_num [P,M,parts,fib]
    | succ k ih =>
      obtain ⟨hp,hm,ht⟩ := ih (by omega)
      have h1 : atQ (k+1) (gen a) ≤ P k := by simpa [P] using parts_bound ha k hk 1
      have h2 : -atQ (k+1) (gen a) ≤ M k := by simpa [M] using parts_bound ha k hk (-1)
      have ep : P (k+1) = max 0 (atQ (k+1) (gen a)) + d * M k := by
        simp [P,M,parts_step hd]
      have em : M (k+1) = max 0 (-atQ (k+1) (gen a)) + d * P k := by
        simp [P,M,parts_step hd]
      have p : P k + d * M k ≤ fib d (k+2) ∧ M k + d * P k ≤ fib d (k+2) := by
        have ht' := mul_le_mul_of_nonneg_left ht hd
        have xp := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hd1)
        have xm := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hd1)
        cases k with
        | zero => simp only [if_true,fib] at ht' xp xm ⊢; constructor <;> linarith
        | succ k =>
          rw [if_neg (by omega)] at ht'
          rw [fib]
          constructor <;> linarith
      have e : d * fib d (k+1) ≤ fib d (k+2) := by
        apply le_trans (mul_le_of_le_one_left (fib_pos _ _).le hd1)
        cases k with
        | zero => simp [fib]
        | succ k =>
          conv_rhs => rw [fib]
          exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (fib_pos _ _).le)
      rw [ep,em,if_neg (by omega)]
      rcases le_total 0 (atQ (k+1) (gen a)) with hz|hz
      · rw [max_eq_right hz,max_eq_left (neg_nonpos.mpr hz)]
        have := mul_le_mul_of_nonneg_left hp hd
        exact ⟨by linarith [p.1], by linarith, by linarith [p.1]⟩
      · rw [max_eq_left hz,max_eq_right (neg_nonneg.mpr hz)]
        have := mul_le_mul_of_nonneg_left hm hd
        exact ⟨by linarith, by linarith [p.2], by linarith [p.2]⟩
  cases n with
  | zero => simp [fib]
  | succ n =>
    obtain ⟨hp,hm,_⟩ := aux n (by omega)
    have h1 := (parts_bound ha n (by omega) 1).trans hp
    have h2 := (parts_bound ha n (by omega) (-1)).trans hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## Finite coefficient tables, rigorous residual bounds, and a verified binary covering -/

abbrev Seq := ℕ → ℚ

def dot (a g : Seq) (k : ℕ) := ∑ i ∈ range (k+1), a i * g (k-i)

def table (v : ℚ) (next : Seq → ℕ → ℚ) : ℕ → List ℚ
  | 0 => [v]
  | k+1 =>
    let prev := table v next k
    prev ++ [next (fun i => prev.getD i 0) k]

def tab (v : ℚ) (next : Seq → ℕ → ℚ) (n : ℕ) : Seq :=
  let xs := table v next n
  fun i => xs.getD i 0

lemma table_length (v : ℚ) (next : Seq → ℕ → ℚ) (n : ℕ) :
    (table v next n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [table,List.length_append,ih,List.length_cons,List.length_nil]

lemma tab_extend {v : ℚ} {next : Seq → ℕ → ℚ} {n i : ℕ} (hi : i ≤ n) :
    tab v next (n+1) i = tab v next n i := by
  simp only [tab,table,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [table_length]; omega)]

lemma tab_agree {v : ℚ} {next : Seq → ℕ → ℚ} {n m i : ℕ} (hi : i ≤ m) (hm : m ≤ n) :
    tab v next n i = tab v next m i := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (tab_extend (hi.trans hn)).trans ih

lemma tab_zero (v : ℚ) (next : Seq → ℕ → ℚ) (n : ℕ) : tab v next n 0 = v := by
  rw [tab_agree le_rfl (Nat.zero_le n)]
  rfl

lemma tab_next {v : ℚ} {next : Seq → ℕ → ℚ} {n k : ℕ} (hk : k < n) :
    tab v next n (k+1) = next (tab v next k) k := by
  rw [tab_agree le_rfl hk]
  change (table v next (k+1)).getD (k+1) 0 = _
  rw [table, List.getD_eq_getElem?_getD, ← table_length v next k,
    List.getElem?_concat_length]
  rfl

def initial (a : Seq) (n : ℕ) := tab 1 (fun g => dot a g) n

lemma dot_congr {a b f g : Seq} {k : ℕ}
    (h : ∀ i, i ≤ k → a i = b i) (e : ∀ i, i ≤ k → f i = g i) :
    dot a f k = dot b g k := by
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)),e _ (Nat.sub_le _ _)]

lemma initial_spec (a : Seq) (n k : ℕ) (hk : k ≤ n) :
    initial a n k = atQ k (gen a) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => rw [initial,tab_zero,gen_zero]
    | succ k =>
      rw [initial,tab_next hk,gen_step]
      exact dot_congr (fun _ _ => rfl) (fun i hi => ih i (by omega) k hi)

lemma residual (a v : Seq) (hv : v 0 = 1) (k : ℕ) :
    atQ (k+1) (gen a) = v (k+1) +
      ∑ i ∈ range (k+1), (dot a v i - v (i+1)) * atQ (k-i) (gen a) := by
  let V : Series := PowerSeries.mk v
  let r (i : ℕ) := dot a v i - v (i+1)
  have eq : ker r = 1 + ker a * V - V := by
    apply PowerSeries.ext
    intro i
    cases i with
    | zero => simp [V,ker,coeff_zero_eq_constantCoeff,hv]
    | succ i =>
      rw [map_sub,map_add,kern_mul,coeff_one, if_neg (by omega), zero_add]
      rw [ker, ← pow_one (X : Series), coeff_mul_X_pow]
      simp [V,r,dot,atQ]
  have id : gen a = V + ker r * gen a := by
    rw [eq]
    linear_combination V * gen_id a
  conv_lhs => rw [id, map_add,kern_mul]
  rw [show atQ (k+1) V = v (k+1) from coeff_mk _ _]

lemma lower_safe {q : ℚ} {a v : Seq} {n : ℕ} (h : 4*q ≤ a 0)
    (hv : v 0 = 1) (hp : ∀ k, k ≤ n → 0 ≤ v k)
    (hr : ∀ k, k < n → v (k+1) ≤ dot a v k) : Safe n q a := by
  refine ⟨h, ?_⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [residual a v hv]
      refine add_nonneg (hp _ hk) (sum_nonneg fun i hi => ?_)
      have := mem_range.mp hi
      exact mul_nonneg (sub_nonneg.mpr (hr i (by omega))) (ih _ (by omega) (by omega))

def radius (m e w : Seq) (k : ℕ) :=
  |dot m w k - w (k+1)| + dot e (fun i => |w i|) k

lemma radius_spec {a m e : Seq} {k : ℕ}
    (h : ∀ i, i ≤ k → |a i - m i| ≤ e i) (w : Seq) :
    |dot a w k - w (k+1)| ≤ radius m e w k := by
  have diff : |dot a w k - dot m w k| ≤ dot e (fun i => |w i|) k := by
    rw [dot,dot,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h _ (Nat.le_of_lt_succ (mem_range.mp hi))) (abs_nonneg _)
  unfold radius
  rw [show dot a w k - w (k+1) = dot m w k - w (k+1) + (dot a w k - dot m w k) by ring]
  exact (abs_add_le _ _).trans (add_le_add le_rfl diff)

lemma upper_bound {a w z u : Seq} {n : ℕ} (hw : w 0 = 1)
    (hr : ∀ k, k < n → |dot a w k - w (k+1)| ≤ z k)
    (hu : 1 ≤ u 0)
    (hs : ∀ k, k < n → |w (k+1)| + dot z u k ≤ u (k+1)) :
    ∀ k, k ≤ n → |atQ k (gen a)| ≤ u k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rwa [gen_zero,abs_one]
    | succ k =>
      rw [residual a w hw]
      refine (abs_add_le _ _).trans (le_trans (add_le_add le_rfl ?_) (hs k hk))
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul]
      have := mem_range.mp hi
      have hz := hr i (by omega)
      exact mul_le_mul hz (ih _ (by omega) (by omega)) (abs_nonneg _)
        ((abs_nonneg _).trans hz)

def midpoint (l u : Seq) (i : ℕ) := (l i + u i)/2
def spread (l u : Seq) (i : ℕ) := (u i - l i)/2
def Inside (n : ℕ) (l u a : Seq) := ∀ i, i < n → l i ≤ a i ∧ a i ≤ u i

lemma Inside.error {n : ℕ} {l u a : Seq} (h : Inside n l u a) (i : ℕ) (hi : i < n) :
    |a i - midpoint l u i| ≤ spread l u i := by
  obtain ⟨h₁,h₂⟩ := h i hi
  rw [abs_le,midpoint,spread]
  constructor <;> linarith

lemma lower_dot {n : ℕ} {l u a v : Seq} (h : Inside n l u a)
    (hp : ∀ i, i ≤ n → 0 ≤ v i) {k : ℕ} (hk : k < n) :
    dot l v k ≤ dot a v k := by
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  exact mul_le_mul_of_nonneg_right (h i (by omega)).1 (hp _ (by omega))

def pick (m : ℕ) (l u : Seq) : ℕ :=
  let score (i : ℕ) := (u i - l i) * (16/25 : ℚ)^i
  (List.range (m+1)).foldl (fun i k => if score i < score k then k else i) 0

/-- Both children include the midpoint. Exhausting the depth budget forces a
successful leaf test, so an unresolved box cannot be discarded. -/
def cover (test : ℕ → Seq → Seq → Bool) : ℕ → ℕ → Seq → Seq → Bool
  | 0,m,l,u => test m l u
  | depth+1,m,l,u =>
    if test m l u then true else
    let i := pick m l u
    let c := midpoint l u i
    let r := max m (i+1)
    cover test depth r l (Function.update u i c) &&
    cover test depth r (Function.update l i c) u

lemma cover_sound {test : ℕ → Seq → Seq → Bool} {n depth m : ℕ} {l u a : Seq}
    {goal : Prop} (inside : Inside n l u a)
    (cert : cover test depth m l u = true)
    (leaf : ∀ m' l' u', m ≤ m' → (∀ i, m' ≤ i → l' i = l i ∧ u' i = u i) →
      Inside n l' u' a → test m' l' u' = true → goal) : goal := by
  induction depth generalizing m l u with
  | zero => exact leaf m l u le_rfl (by simp) inside cert
  | succ depth ih =>
    rw [cover] at cert
    split at cert
    · exact leaf m l u le_rfl (by simp) inside (by assumption)
    · let i := pick m l u
      let c := midpoint l u i
      let r := max m (i+1)
      have hm : m ≤ r := le_max_left _ _
      have hi : i < r := Nat.lt_of_succ_le (le_max_right m (i+1))
      obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp cert
      rcases le_total (a i) c with hl|hr
      · refine ih (m:=r) (l:=l) (u:=Function.update u i c) ?_ cl ?_
        · intro j hj
          by_cases h : j = i
          · subst j; exact ⟨(inside i hj).1,by simpa using hl⟩
          · simpa [Function.update_of_ne h] using inside j hj
        · intro s x y hs eq
          apply leaf s x y (hm.trans hs)
          intro j hj
          simpa [Function.update_of_ne (show j ≠ i by omega)] using eq j hj
      · refine ih (m:=r) (l:=Function.update l i c) (u:=u) ?_ cr ?_
        · intro j hj
          by_cases h : j = i
          · subst j; exact ⟨by simpa using hr,(inside i hj).2⟩
          · simpa [Function.update_of_ne h] using inside j hj
        · intro s x y hs eq
          apply leaf s x y (hm.trans hs)
          intro j hj
          simpa [Function.update_of_ne (show j ≠ i by omega)] using eq j hj

/-! ## Computable box tests for orders 10 through 59 -/

def memo (n : ℕ) (f : Seq) : Seq :=
  let xs := (List.range (n+1)).map f
  fun i => xs.getD i 0

lemma memo_eq {n i : ℕ} (h : i ≤ n) (f : Seq) : memo n f i = f i := by
  simp [memo,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show i <
    ((List.range (n+1)).map f).length by simp; omega),show i < n+1 by omega]

def readSeq (xs : List ℚ) : Seq := fun i => xs.getD i 0

def boundTable (m e : Seq) (n : ℕ) : Seq :=
  let w := readSeq (table 1 (fun g => dot m g) n)
  let z := readSeq ((List.range (n+1)).map (dot e (fun i => |w i|)))
  tab 1 (fun g k => |w (k+1)| + dot z g k) n

def finiteTest (n : ℕ) (q target : ℚ) (_ : ℕ) (l u : Seq) : Bool :=
  (decide (4*q ≤ l 0) && (let v := readSeq (table 1 (fun g => dot l g) n); decide (∀ i < n+1, 0 ≤ v i))) ||
   decide (boundTable (readSeq ((List.range (n+1)).map (midpoint l u))) (readSeq ((List.range (n+1)).map (spread l u))) n n < target)

def qn (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)
def dn (n j : ℕ) : ℚ := (↑(n+1-j) : ℚ) * qn n
def alt (n j : ℕ) := code (dn n j) (qn n) (zig n j)
def winner (n : ℕ) := if n=10 then 1 else 0
def target (n : ℕ) := initial (alt n (winner n)) n n

def botSeq (n j : ℕ) (i : ℕ) :=
  min ((-dn n j)^i * qn n) ((-dn n j)^i * (if j=0 then n else n+1 : ℕ) * qn n)
def topSeq (n j : ℕ) (i : ℕ) :=
  max ((-dn n j)^i * qn n) ((-dn n j)^i * (if j=0 then n else n+1 : ℕ) * qn n)

def finiteCheck (n j : ℕ) : Bool :=
  cover (finiteTest n (qn n) (target n)) 55 1 (readSeq ((List.range (n+1)).map (botSeq n j))) (readSeq ((List.range (n+1)).map (topSeq n j)))

/-! ## Soundness of both finite tests -/

lemma initial_step (l : Seq) {n k : ℕ} (h : k < n) :
    initial l n (k+1) = dot l (initial l n) k := by
  rw [initial_spec _ _ _ h,gen_step]
  exact dot_congr (fun _ _ => rfl) fun i hi =>
    (initial_spec l n i (by omega)).symm

lemma finiteTest_ok {n m : ℕ} {q t : ℚ} {l u a : Seq} (hn : 0 < n)
    (h : Inside n l u a) (cert : finiteTest n q t m l u = true) :
    Safe n q a ∨ |atQ n (gen a)| < t := by
  rw [finiteTest, Bool.or_eq_true, Bool.and_eq_true] at cert
  rcases cert with ⟨h1,h2⟩|hs
  · left
    have hp : ∀ i, i ≤ n → 0 ≤ initial l n i := by
      have hpos : ∀ i < n+1, 0 ≤ initial l n i := of_decide_eq_true h2
      exact fun i hi => hpos i (Nat.lt_succ_of_le hi)
    refine lower_safe (v := initial l n) ((of_decide_eq_true h1).trans (h 0 hn).1)
      (tab_zero _ _ _) hp fun k hk => ?_
    rw [initial_step l hk]
    exact lower_dot h hp hk
  · right
    let c := memo n (midpoint l u)
    let e := memo n (spread l u)
    let w := initial c n
    let z := memo n (dot e (fun i => |w i|))
    let step := fun (g : Seq) (k : ℕ) => |w (k+1)| + dot z g k
    have lt : tab 1 step n n < t := of_decide_eq_true hs
    have hr (k : ℕ) (hk : k < n) : |dot a w k - w (k+1)| ≤ z k := by
      have hp (i : ℕ) (hi : i ≤ k) : |a i - c i| ≤ e i := by
        simp only [c,e,memo_eq (hi.trans hk.le)]
        exact h.error i (by omega)
      have hx := radius_spec hp w
      rw [radius,show w (k+1) = dot c w k from initial_step c hk,
        sub_self,abs_zero,zero_add] at hx
      rw [show z k = _ from memo_eq hk.le (dot e (fun i => |w i|))]
      rwa [show w (k+1) = dot c w k from initial_step c hk]
    apply lt_of_le_of_lt _ lt
    refine upper_bound (w:=w) (tab_zero _ _ _) hr (tab_zero 1 step n).ge ?_ n le_rfl
    intro k hk
    rw [tab_next hk]
    exact le_of_eq (congrArg (|w (k+1)| + ·)
      (dot_congr (fun _ _ => rfl) (fun i hi => tab_agree hi hk.le)))

lemma qnpos (n : ℕ) : 0 < qn n := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)

lemma qscale (n : ℕ) : ((n : ℚ)+1)*qn n = 1 := by
  unfold qn
  field_simp

lemma inside_box {n j : ℕ} {a : ℕ → ℕ} (ha : Legal n (n+1-j) a) :
    Inside n (memo n (botSeq n j)) (memo n (topSeq n j)) (code (dn n j) (qn n) a) := by
  intro i hi
  rw [memo_eq hi.le,memo_eq hi.le,botSeq,topSeq,code]
  have h0 : (1:ℚ) ≤ a i := by exact_mod_cast ha.pos i hi
  have h1 : (a i : ℚ) ≤ ↑(if j=0 then n else n+1 : ℕ) := by
    have := ha.upper i hi
    have := ha.skip i hi
    split <;> norm_cast
    omega
  have p := qnpos n
  rw [← mul_assoc]
  rcases le_total 0 ((-dn n j)^i) with h|h
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right h h0) p.le),
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h) p.le) (le_max_right _ _)⟩
  · have w := mul_le_mul_of_nonpos_left h0 h
    rw [mul_one] at w
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonpos_left h1 h) p.le),
      le_trans (mul_le_mul_of_nonneg_right w p.le) (le_max_left _ _)⟩

lemma finite_ok {n j : ℕ} {a : ℕ → ℕ} (hn : 0 < n) (ha : Legal n (n+1-j) a)
    (hc : finiteCheck n j = true) :
    Safe n (qn n) (code (dn n j) (qn n) a) ∨
    |atQ n (gen (code (dn n j) (qn n) a))| < target n := by
  unfold finiteCheck at hc
  exact cover_sound (inside_box ha) hc (fun _ _ _ _ _ h e => finiteTest_ok hn h e)

/-! ## Joint finite certificate for 50 orders and three choices of the subdiagonal -/

def fibTab (d : ℚ) (n : ℕ) :=
  tab 1 (fun v i => if i < 2 then 1 else v i + d^2 * v (i-1)) n n

def finiteAlt (n j : ℕ) : Bool :=
  let q := qn n
  let d := dn n j
  let b := readSeq (table 1 (fun g => dot (alt n j) g) n)
  decide ((j ≠ winner n → b n < target n) ∧ 1-q ≤ b 1 ∧ -3*q ≤ b 2 - d^2 ∧
    ∀ k < n-2, 3*q < b (k+3) - d^2 * b (k+1))

def orders (n : ℕ) : Bool :=
  decide (fibTab (dn n 3) n < target n) &&
    (List.range 3).all (fun j => finiteAlt n j && finiteCheck n j)

theorem finiteCert : ∀ n < 60, 10 ≤ n → orders n = true := by native_decide

/-! ## Uniform tests with a degree-eight prefix and two-periodic input tails -/

def rho : ℚ := 16/25
def growth : ℚ := 25/16
def tau : ℚ := 11/8

def fullLo (i : ℕ) : ℚ := if i%2=0 then 0 else -1
def fullHi (i : ℕ) : ℚ := if i%2=0 then 1 else 0

def extend (xs : List ℚ) (i : ℕ) :=
  if i ≤ 8 then xs.getD i 0 else tau^(i-8)*xs.getD 8 0

def err (l v : Seq) (k : ℕ) := dot l v k - v (k+1)

def positiveTest (m : ℕ) (l : Seq) : Bool :=
  let xs := table 1 (fun g => dot l g) 8
  let v := extend xs
  let h := m+8
  let r := err l v
  decide (1/4 ≤ l 0) && (List.range 9).all (fun i => decide (0 ≤ v i)) &&
    decide (∀ i < h+4, 0 ≤ r i) && decide (r h ≤ r (h+2) ∧ r (h+1) ≤ r (h+3))

def mass (z : Seq) (h : ℕ) :=
  (∑ i ∈ range h, z i * rho^(i+1)) +
    (z h * rho^(h+1) + z (h+1) * rho^(h+2))/(1-rho^2)

def smallTest (m : ℕ) (l u : Seq) : Bool :=
  let c := midpoint l u
  let e := spread l u
  let w := readSeq (table 1 (fun g => dot c g) 8)
  decide (mass (radius c e w) (m+9) ≤ 1)

def uniformTest (m : ℕ) (l u : Seq) := positiveTest m l || smallTest m l u

/-! ## A single covering certificate for all large orders -/

theorem uniformCert :
    cover (fun m l u => decide (m ≤ 60) && uniformTest m l u) 36 1 fullLo fullHi = true := by
  native_decide

/-! ## Propagation of the lower bound through the periodic tail -/

lemma dot_swap (l v : Seq) (k : ℕ) : dot l v k = dot v l k := by
  unfold dot
  rw [← sum_range_reflect (fun i => l i * v (k-i))]
  refine sum_congr rfl fun i hi => ?_
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

lemma filtered {t : ℚ} {v : Seq} (hv : ∀ k, 8 ≤ k → v (k+1) = t * v k)
    (l : Seq) (k : ℕ) (hk : 8 ≤ k) :
    dot l v (k+1) - t * dot l v k =
    v 0 * l (k+1) + ∑ i ∈ range 8, (v (i+1) - t*v i)*l (k-i) := by
  rw [dot_swap l v (k+1),dot_swap l v k,dot,dot,sum_range_succ',add_comm,add_sub_assoc,
    Nat.sub_zero, mul_sum,← sum_sub_distrib]
  congr 1
  rw [← sum_subset (s₁:=range 8) (s₂:=range (k+1)) (range_mono (by omega))]
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · intro i _ hi
    have hii : 8 ≤ i := by simpa using hi
    rw [hv _ hii, Nat.add_sub_add_right]
    ring

def Period (m : ℕ) (l : Seq) := ∀ i, m ≤ i → l (i+2) = l i

lemma err_step {m : ℕ} {l v : Seq} {t : ℚ} (hl : Period m l)
    (hv : ∀ k, 8 ≤ k → v (k+1) = t * v k) (k : ℕ) (hk : m+8 ≤ k) :
    err l v (k+3) - err l v (k+1) = t * (err l v (k+2) - err l v k) := by
  have h : dot l v (k+2+1) - t * dot l v (k+2) =
      dot l v (k+1) - t * dot l v k := by
    rw [filtered hv _ _ (by omega),filtered hv _ _ (by omega),
      hl (k+1) (by omega)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show k+2-i = k-i+2 by omega,hl _ (by omega)]
  unfold err
  rw [hv (k+3) (by omega),hv (k+1) (by omega)]
  linarith

lemma pos_forever {m : ℕ} {l v : Seq} (hl : Period m l)
    (hv : ∀ k, 8 ≤ k → v (k+1) = tau * v k)
    (a : ∀ i < m+8+4, 0 ≤ err l v i)
    (b : err l v (m+8) ≤ err l v (m+8+2)) : ∀ i, 0 ≤ err l v i := by
  have h (k : ℕ) (hk : m+8 ≤ k) : 0 ≤ err l v (k+2) - err l v k := by
    induction k,hk using Nat.le_induction with
    | base => exact sub_nonneg.mpr b
    | succ k hk ih =>
      rw [err_step hl hv k hk]
      exact mul_nonneg (by norm_num [tau]) ih
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < m+8+4
    · exact a i hi
    · have ht := h (i-2) (by omega)
      rw [show i-2+2 = i by omega] at ht
      exact (ih (i-2) (by omega)).trans (sub_nonneg.mp ht)

lemma positive_ok {n m : ℕ} {l u a : Seq} {q : ℚ}
    (hn : 0 < n) (hq : 4*q ≤ 1/4) (hl : Period m l) (hi : Inside n l u a)
    (hc : positiveTest m l = true) : Safe n q a := by
  let xs := table 1 (fun g => dot l g) 8
  let v := extend xs
  simp only [positiveTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4,_⟩ := hc
  have tail (k : ℕ) (hk : 8 ≤ k) : v (k+1) = tau * v k := by
    unfold v extend
    split_ifs with hs ht ht
    · omega
    · omega
    · rw [show k=8 by omega]; ring
    · rw [show k+1-8 = k-8+1 by omega,pow_succ]; ring
  have hp (i : ℕ) : 0 ≤ v i := by
    by_cases h : i ≤ 8
    · exact h2 i (by omega)
    · have h8 : 0 ≤ xs.getD 8 0 := h2 8 (by decide)
      simp only [v,extend, if_neg h]
      exact mul_nonneg (pow_nonneg (by norm_num [tau]) _) h8
  have hv : v 0 = 1 := by
    change initial l 8 0 = 1
    rw [initial,tab_zero]
  refine lower_safe (hq.trans (h1.trans (hi 0 hn).1)) hv (fun i _ => hp i) fun k hk => ?_
  exact (sub_nonneg.mp (pos_forever hl tail h3 h4 k)).trans
    (lower_dot hi (fun i _ => hp i) hk)

/-! ## Geometric summation of the residual majorant and the upper bound -/

lemma radius_period {m : ℕ} {l u : Seq} (hl : Period m l) (hu : Period m u)
    {v : Seq} (hv : ∀ i, 8 < i → v i = 0) :
    Period (m+9) (radius (midpoint l u) (spread l u) v) := by
  have step (w : Seq) (hw : ∀ i, 8 < i → w i = 0) (f : Seq) (hf : Period m f) :
      Period (m+9) (err f w) := by
    intro i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have ht (k : ℕ) (hk : 8 ≤ k) : w (k+1) = 0 * w k := by rw [hw _ (by omega),zero_mul]
    exact sub_eq_zero.mp ((err_step hf ht k (by omega)).trans (zero_mul _))
  have hc : Period m (midpoint l u) := fun i hi => by rw [midpoint,hl _ hi,hu _ hi,midpoint]
  have he : Period m (spread l u) := fun i hi => by rw [spread,hl _ hi,hu _ hi,spread]
  have ha (i : ℕ) (hi : 8 < i) : |v i| = 0 := by simp [hv i hi]
  intro i hi
  have h₁ := step v hv _ hc i hi
  have h₂ := step _ ha _ he i hi
  simp only [err,ha (i+2+1) (by omega),ha (i+1) (by omega),sub_zero] at h₂
  unfold err at h₁
  rw [radius,radius,h₁,h₂]

lemma mass_bound {h : ℕ} {z : Seq} (hp : Period h z)
    (hz : ∀ i, 0 ≤ z i) (hc : mass z h ≤ 1) (k : ℕ) :
    ∑ i ∈ range (k+1), z i * rho^(i+1) ≤ 1 := by
  have step (i : ℕ) (hi : h ≤ i) : mass z (i+2) = mass z i := by
    rw [mass,mass,sum_range_succ,sum_range_succ,hp i hi,hp (i+1) (by omega)]
    rw [show rho^(i+2+1) = rho^(i+1)*rho^2 from pow_add rho (i+1) 2,
        show rho^(i+2+2) = rho^(i+2)*rho^2 from pow_add _ _ _]
    unfold rho
    ring
  have hs (i : ℕ) : mass z (h+2*i) ≤ 1 := by
    induction i with
    | zero => simpa using hc
    | succ i ih => rw [Nat.mul_succ,← Nat.add_assoc,step _ (by omega)]; exact ih
  apply le_trans _ (hs (k+1))
  rw [mass]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) ?_) (le_add_of_nonneg_right ?_)
  · intro i _ _
    exact mul_nonneg (hz _) (pow_nonneg (by norm_num [rho]) _)
  · have hr : 0 < rho := by norm_num [rho]
    exact div_nonneg (add_nonneg (mul_nonneg (hz _) (pow_nonneg hr.le _))
      (mul_nonneg (hz _) (pow_nonneg hr.le _))) (by norm_num [rho])

lemma small_ok {n m : ℕ} {l u a : Seq}
    (hl : Period m l) (hu : Period m u) (hi : Inside n l u a)
    (heu : ∀ j, l j ≤ u j) (hc : smallTest m l u = true)
    (h0 : ∀ k, k ≤ 8 → k ≤ n → |atQ k (gen a)| ≤ growth^k) :
    |atQ n (gen a)| ≤ growth^n := by
  let c := midpoint l u
  let e := spread l u
  let w := initial c 8
  let z := radius c e w
  have hw : w 0 = 1 := tab_zero _ _ _
  have hv (i : ℕ) (h : 8 < i) : w i = 0 := by
    simp only [w,initial,tab,List.getD_eq_getElem?_getD,List.getElem?_eq_none
      (by rw [table_length]; omega : (table 1 (fun g => dot c g) 8).length ≤ i)]
    rfl
  have hp : Period (m+9) z := radius_period hl hu hv
  have hb : mass z (m+9) ≤ 1 := of_decide_eq_true hc
  have hz (i : ℕ) : 0 ≤ z i := by
    exact add_nonneg (abs_nonneg _) (sum_nonneg fun j _ =>
      mul_nonneg (div_nonneg (sub_nonneg.mpr (heu j)) (by norm_num)) (abs_nonneg _))
  have hg : 0 < growth := by norm_num [growth]
  suffices hh : ∀ k, k ≤ n → |atQ k (gen a)| ≤ growth^k from hh _ le_rfl
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : k ≤ 8
    · exact h0 k hs hk
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [residual a w hw,hv _ (by omega), zero_add]
    have e' (i : ℕ) (hi : i ≤ r) : rho^(i+1)*growth^(r+1) = growth^(r-i) := by
      rw [show r+1 = i+1+(r-i) by omega,pow_add growth (i+1) (r-i), ← mul_assoc, ← mul_pow,
        show rho*growth = 1 by norm_num [rho,growth],one_pow,one_mul]
    have t := mul_le_mul_of_nonneg_right (mass_bound hp hz hb r) (pow_pos hg (r+1)).le
    rw [one_mul, sum_mul] at t
    apply le_trans (abs_sum_le_sum_abs _ _) (le_trans _ t)
    refine sum_le_sum fun i h => ?_
    have hr := mem_range.mp h
    rw [abs_mul, mul_assoc (z i), e' i (by omega)]
    exact mul_le_mul (radius_spec (fun j hj => hi.error j (by omega)) _)
      (ih _ (by omega) (by omega)) (abs_nonneg _) (hz i)

/-! ## Applying the uniform dichotomy to legal matrix entries -/

lemma qsmall {n : ℕ} (hn : 10 ≤ n) : qn n < 1/4 := by
  have h : (10:ℚ) ≤ n := by exact_mod_cast hn
  nlinarith [qscale n,mul_le_mul_of_nonneg_right h (qnpos n).le]

lemma dpos {n j : ℕ} (hn : 10 ≤ n) (hj : j ≤ 3) : 0 < dn n j := by
  exact mul_pos (Nat.cast_pos.mpr (by omega)) (qnpos n)

lemma bounded (n b : ℕ) (h : b ≤ n+1) : (b : ℚ) * qn n ≤ 1 := by
  have hb : (b : ℚ) ≤ (n : ℚ)+1 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right hb (qnpos n).le).trans_eq (qscale n)

lemma code_unit {n b : ℕ} {a : ℕ → ℕ} (ha : Legal n b a) (i : ℕ) (hi : i < n) :
    ∃ u : ℚ, 0 ≤ u ∧ u ≤ 1 ∧ code (b * qn n) (qn n) a i = (-(b * qn n))^i * u :=
  ⟨a i * qn n, mul_nonneg (Nat.cast_nonneg _) (qnpos _).le,
    bounded _ _ (ha.upper i hi),rfl⟩

lemma code_inside {n b : ℕ} {a : ℕ → ℕ} (ha : Legal n b a) :
    Inside n fullLo fullHi (code (b * qn n) (qn n) a) := by
  intro i hi
  obtain ⟨u,h0,h1,he⟩ := code_unit ha i hi
  let d := b * qn n
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) (qnpos _).le
  have ht : d^i * u ≤ 1 := (mul_le_of_le_one_left h0 (pow_le_one₀ hd (bounded _ _ ha.bmax))).trans h1
  have hp := mul_nonneg (pow_nonneg hd i) h0
  rw [he,fullLo,fullHi]
  split_ifs with h
  · rw [(show Even i from ⟨i/2, by omega⟩).neg_pow]
    exact ⟨hp,ht⟩
  · rw [(show Odd i from ⟨i/2, by omega⟩).neg_pow,neg_mul]
    exact ⟨neg_le_neg ht,neg_nonpos.mpr hp⟩

lemma initial_growth {a : Seq} {n : ℕ} (ha : Inside n fullLo fullHi a)
    (k : ℕ) (hk : k ≤ 8) (hkn : k ≤ n) : |atQ k (gen a)| ≤ growth^k := by
  have h : |atQ k (gen a)| ≤ fib 1 k := by
    apply coarse zero_le_one le_rfl
    intro i hi
    obtain ⟨hl,hu⟩ := ha i (by omega)
    unfold fullLo at hl
    unfold fullHi at hu
    split_ifs at hl hu with h
    · exact ⟨a i,hl,hu,by rw [(show Even i from ⟨i/2,by omega⟩).neg_pow,one_pow,one_mul]⟩
    · exact ⟨-a i,neg_nonneg.mpr hu,by linarith,by
        rw [(show Odd i from ⟨i/2,by omega⟩).neg_pow,one_pow];ring⟩
  exact h.trans (by interval_cases k <;> norm_num [fib,growth])

theorem uniform_ok {a : Seq} {n : ℕ} (hn : 60 ≤ n) (ha : Inside n fullLo fullHi a) :
    Safe n (qn n) a ∨ |atQ n (gen a)| ≤ growth^n := by
  refine cover_sound ha uniformCert ?_
  intro m l u _ tail hi hc
  rw [Bool.and_eq_true,decide_eq_true_eq,uniformTest,Bool.or_eq_true] at hc
  have pp (i : ℕ) (h : m ≤ i) : l (i+2) = l i ∧ u (i+2) = u i := by
    rw [(tail _ h).1,(tail _ h).2,(tail (i+2) (by omega)).1,(tail (i+2) (by omega)).2]
    simp [fullLo,fullHi]
  have pl : Period m l := fun i h => (pp i h).1
  have pu : Period m u := fun i h => (pp i h).2
  obtain ⟨hm,hc⟩ := hc
  rcases hc with hp|hs
  · left
    have h : (60:ℚ) ≤ n := by exact_mod_cast hn
    apply positive_ok (by omega) _ pl hi hp
    nlinarith [qscale n,mul_le_mul_of_nonneg_right h (qnpos n).le,qnpos n]
  · right
    refine small_ok pl pu hi ?_ hs (initial_growth ha)
    intro i
    by_cases h : i < n
    · exact (hi i h).1.trans (hi i h).2
    · rw [(tail i (by omega)).1,(tail i (by omega)).2,fullLo,fullHi]
      split <;> norm_num

/-! ## Reduction to three explicit rows and the absolute envelope -/

theorem fib_tab (d : ℚ) (n : ℕ) : fibTab d n = fib d n := by
  let step := fun (v : Seq) (i : ℕ) => if i < 2 then (1:ℚ) else v i + d^2 * v (i-1)
  suffices h : ∀ i, i ≤ n → tab 1 step n i = fib d i from h n le_rfl
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rw [tab_zero,fib]
    | 1 => rw [tab_next hi]; rfl
    | 2 => rw [tab_next hi]; rfl
    | i+3 =>
      rw [tab_next hi, fib]
      unfold step
      rw [if_neg (by omega)]
      have h (j : ℕ) (hj : j ≤ i+2) : tab 1 step (i+2) j = fib d j :=
        (tab_agree hj (show i+2 ≤ n by omega)).symm.trans (ih j (by omega) (by omega))
      exact congrArg₂ (· + ·) (h _ le_rfl) (congrArg (d^2 * ·) (h (i+1) (by omega)))

lemma target_eq (n : ℕ) : target n = atQ n (gen (alt n (winner n))) :=
  initial_spec _ _ _ le_rfl

lemma target_value (n : ℕ) :
    target n = qn n ^ n * value n (n+1-winner n) (zig n (winner n)) := by
  rw [target_eq]
  exact scaled _ _ _ _

structure Bounds (n : ℕ) : Prop where
  small : fib (dn n 3) n < target n
  good : ∀ j, j ≤ 2 → Good n (qn n) (dn n j) (gen (alt n j))
  compare : ∀ j, j ≤ 2 → j ≠ winner n → atQ n (gen (alt n j)) < target n
  signs : ∀ j, j ≤ 2 → ∀ a, Legal n (n+1-j) a →
    Safe n (qn n) (code (dn n j) (qn n) a) ∨
    |atQ n (gen (code (dn n j) (qn n) a))| < target n

theorem finite_bounds {n : ℕ} (hn : 10 ≤ n) (ht : n < 60) : Bounds n := by
  have cert := finiteCert n ht hn
  simp only [orders, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    fib_tab] at cert
  have aux (j : ℕ) (hj : j ≤ 2) :
      Good n (qn n) (dn n j) (gen (alt n j)) ∧
      (j ≠ winner n → atQ n (gen (alt n j)) < target n) := by
    have h := (cert.2 j (by omega)).1
    simp only [finiteAlt,decide_eq_true_eq] at h
    let d := dn n j
    let b := initial (alt n j) n
    change (j ≠ winner n → b n < target n) ∧ 1-qn n ≤ b 1 ∧
      -3*qn n ≤ b 2 - d^2 ∧ ∀ k < n-2, 3*qn n < b (k+3) - d^2*b (k+1) at h
    have e (i : ℕ) (hi : i ≤ n) : atQ i (gen (alt n j)) = b i :=
      (initial_spec _ _ _ hi).symm
    refine ⟨⟨gen_zero _,?_,?_,?_⟩,?_⟩
    · rw [e 1 (by omega)]; exact h.2.1
    · rw [e 2 (by omega)]; exact h.2.2.1
    · intro k hk
      rw [e _ hk,e (k+1) (by omega)]
      exact h.2.2.2 k (by omega)
    · rw [e n le_rfl]; exact h.1
  exact ⟨cert.1,fun j hj => (aux j hj).1,fun j hj => (aux j hj).2,
    fun j hj _ ha => finite_ok (by omega) ha (cert.2 j (by omega)).2⟩

def OptimalRow (n b : ℕ) (a : ℕ → ℕ) : Prop :=
  b = n+1-winner n ∧ ∀ i, i < n → a i = zig n (winner n) i

theorem reduce_max {n b : ℕ} {a : ℕ → ℕ} (hn : 10 ≤ n) (h : Bounds n)
    (ha : Legal n b a) (ne : ¬ OptimalRow n b a) :
    value n b a < value n (n+1-winner n) (zig n (winner n)) := by
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (qnpos n).le n)
  rw [← target_value, ← scaled]
  have hb := ha.bmax
  by_cases hs : b ≤ n+1-3
  · have hd := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hs) (qnpos n).le
    have hc := coarse (mul_nonneg (Nat.cast_nonneg b) (qnpos n).le) (bounded n b hb)
      n (code_unit ha)
    exact lt_of_le_of_lt (((le_abs_self _).trans hc).trans (fib_mono
      (mul_nonneg (Nat.cast_nonneg b) (qnpos n).le) hd n)) h.small
  obtain ⟨j,hj,rfl⟩ : ∃ j, j ≤ 2 ∧ b = n+1-j := ⟨n+1-b, by omega, by omega⟩
  have hu (i : ℕ) (hi : i < n) : code (dn n j) (qn n) a i ≤ 1 := by
    exact ((code_inside ha i hi).2).trans (by unfold fullHi; split <;> norm_num)
  rcases h.signs j hj a ha with safe | small
  · by_cases he : ∀ i, i < n → a i = zig n j i
    · have hj' : j ≠ winner n := by
        intro eq; subst j; exact ne ⟨rfl,he⟩
      have heq : value n (n+1-j) a = value n (n+1-j) (zig n j) := by
        unfold value det
        congr 1
        ext i k
        simp only [ht,Matrix.of_apply,he (k.val-i.val) (by omega)]
      rw [scaled,heq,← scaled]
      exact h.compare j hj hj'
    · push_neg at he
      have hl := strict_compare hn hj rfl ha (qnpos n) (qsmall hn) (dpos hn (by omega : j ≤ 3))
        (h.good j hj) safe hu he
      apply lt_of_lt_of_le hl
      by_cases hw : j = winner n
      · subst j; exact (target_eq n).ge
      · exact (h.compare j hj hw).le
  · exact lt_of_le_of_lt (le_abs_self _) small

theorem order_ten {b : ℕ} {a : ℕ → ℕ} (ha : Legal 10 b a) (ne : ¬ OptimalRow 10 b a) :
    value 10 b a < 375143740311 ∧ value 10 10 (zig 10 1) = 375143740311 := by
  have h : value 10 10 (zig 10 1) = 375143740311 := by
    apply mul_left_cancel₀ (pow_ne_zero 10 (qnpos 10).ne')
    exact (target_value 10).symm.trans (by native_decide)
  exact ⟨(reduce_max (by decide) (finite_bounds (by decide) (by decide)) ha ne).trans_eq h,h⟩

/-! ## A common recurrence of order at most six for the four comparison sequences -/

def dval (q : ℚ) (j : ℕ) := 1 - j*q

def digit (q : ℚ) (j i : ℕ) : ℚ :=
  if j = 3 then (if i%2=0 then 1 else 0)
  else if i%2=0 then 1 - ((↑(i/2) : ℚ) + if j ≤ i/2 then 1 else 0) * q
  else (↑(i/2) + 1) * q

def raw (q : ℚ) (j i : ℕ) := (-dval q j)^i * digit q j i
def model (q : ℚ) (j k : ℕ) := atQ k (gen (raw q j))

lemma dn_eq {n j : ℕ} (hj : j ≤ n+1) : dn n j = dval (qn n) j := by
  rw [dn,dval,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one,sub_mul,qscale]

lemma alt_eq {n j i : ℕ} (hn : 10 ≤ n) (hj : j ≤ 2) (hi : i < n) :
    alt n j i = raw (qn n) j i := by
  rw [alt,code,dn_eq (by omega),raw,digit,if_neg (by omega)]
  congr 1
  unfold zig
  split_ifs
  · rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    linear_combination qscale n
  · rw [Nat.sub_zero,Nat.cast_sub (by omega)]
    push_cast
    linear_combination qscale n
  · push_cast; rfl

lemma model_eq {n j : ℕ} (hn : 10 ≤ n) (hj : j ≤ 2) (k : ℕ) (hk : k ≤ n) :
    atQ k (gen (alt n j)) = model (qn n) j k := by
  unfold model
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [gen_step,gen_step]
      exact dot_congr (fun i hi => alt_eq hn hj (by omega))
        (fun i hi => ih i (by omega) (by omega))

def numer (q : ℚ) (j : ℕ) : Seq
  | 0 => 1
  | 1 => if j=3 then -1 else -dval q j
  | 2 => -(dval q j)^2
  | 3 => if j=3 then (dval q j)^2 else (dval q j)^3
  | _+4 => 0

def lag (q : ℚ) (j : ℕ) := err (raw q j) (numer q j)

lemma lag_zero {j : ℕ} (hj : j ≤ 3) (q : ℚ) (i : ℕ) (hi : 6 ≤ i) :
    lag q j i = 0 := by
  let d := dval q j
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ i by omega)
  rw [lag,err,dot_swap,dot,sum_range_succ',sum_range_succ',sum_range_succ',sum_range_succ']
  simp only [numer, zero_mul,sum_const_zero,zero_add,Nat.sub_zero,
    Nat.add_sub_add_right,sub_zero]
  change (if j=3 then d^2 else d^3) * raw q j k +
    -(d^2) * raw q j (k+1) + (if j=3 then -1 else -d)*raw q j (k+2) +
    1 * raw q j (k+3) = 0
  unfold raw
  rw [pow_succ,pow_succ,pow_succ]
  by_cases h : j = 3
  · simp only [digit,h,if_true, show (k+3)%2=(k+1)%2 by omega, show (k+2)%2=k%2 by omega]
    unfold d; simp only [h]; ring
  · have hj' : j ≤ 2 := by omega
    simp only [h,if_false,digit]
    rcases show k%2 = 0 ∨ k%2 = 1 by omega with hk|hk
    · rw [if_pos hk,if_neg (by omega : (k+1)%2≠0),if_pos (by omega : (k+2)%2=0),
        if_neg (by omega : (k+3)%2≠0)]
      simp only [if_pos (show j ≤ k/2 by omega),if_pos (show j ≤ (k+2)/2 by omega),
        show (k+2)/2=k/2+1 by omega,show (k+3)/2=k/2+1 by omega,
        show (k+1)/2=k/2 by omega]
      simp only [if_pos (show j ≤ k/2+1 by omega),if_pos (show j ≤ k/2+2 by omega)]
      push_cast
      unfold d
      ring
    · simp only [if_neg (show k%2≠0 by omega),if_pos (show (k+1)%2=0 by omega),
        if_neg (show (k+2)%2≠0 by omega),if_pos (show (k+3)%2=0 by omega),
        if_pos (show j ≤ (k+1)/2 by omega),if_pos (show j ≤ (k+3)/2 by omega),
        show (k+3)/2=k/2+2 by omega,show (k+2)/2=k/2+1 by omega,
        show (k+1)/2=k/2+1 by omega]
      simp only [if_pos (show j ≤ k/2+1 by omega),if_pos (show j ≤ k/2+2 by omega)]
      push_cast
      unfold d
      ring

def op (r g : Seq) (k : ℕ) :=
  g (k+6) - (r 0*g (k+5) + r 1*g (k+4) + r 2*g (k+3) +
    r 3*g (k+2) + r 4*g (k+1) + r 5*g k)

lemma model_rec (q : ℚ) {j : ℕ} (hj : j ≤ 3) (k : ℕ) :
    op (lag q j) (model q j) k = 0 := by
  have h : model q j (k+6) = numer q j (k+6) +
      ∑ i ∈ range (k+6), lag q j i * model q j (k+5-i) :=
    residual _ _ (by rfl) (k+5)
  rw [numer,zero_add, ← sum_subset (s₁:=range 6) (range_mono (by omega))] at h
  · simp only [sum_range_succ,sum_range_zero,zero_add] at h
    unfold op
    rw [h]
    simp
  · intro i _ hi
    rw [lag_zero hj _ _ (by simpa using hi),zero_mul]

/-! ## Exact arithmetic on coefficient lists and positivity on 0 < q ≤ 1/60 -/

/-! Executable polynomials in q, with constant coefficient first. -/
namespace Cert
abbrev P := List ℚ

def ev (x : ℚ) : P → ℚ
  | [] => 0
  | a::b => a + x * ev x b

def plus : P → P → P
  | [], b => b
  | a::b, [] => a::b
  | a::b, c::e => (a+c)::plus b e

def scale (c : ℚ) (p : P) := p.map (c * ·)
def minus (p t : P) := plus p (scale (-1) t)

def times : P → P → P
  | [], _ => []
  | a::b,c => plus (scale a c) (0::times b c)

def power (p : P) : ℕ → P
  | 0 => [1]
  | i+1 => times (power p i) p

@[simp] lemma ev_const (x y : ℚ) : ev x [y] = y := by simp [ev]
@[simp] lemma ev_var (x : ℚ) : ev x [0,1] = x := by simp [ev]
@[simp] lemma ev_plus (x : ℚ) (p t : P) : ev x (plus p t) = ev x p + ev x t := by
  induction p generalizing t with
  | nil => simp [plus,ev]
  | cons a b ih =>
    cases t <;> simp [plus,ev,ih]
    ring

@[simp] lemma ev_scale (x c : ℚ) (p : P) : ev x (scale c p) = c*ev x p := by
  induction p with
  | nil => simp [scale,ev]
  | cons a b ih =>
    change c*a+x*ev x (scale c b) = c*(a+x*ev x b)
    rw [ih]; ring

@[simp] lemma ev_minus (x : ℚ) (p t : P) : ev x (minus p t) = ev x p - ev x t := by
  simp [minus,sub_eq_add_neg]

@[simp] lemma ev_times (x : ℚ) (p t : P) : ev x (times p t) = ev x p * ev x t := by
  induction p with
  | nil => simp [times,ev]
  | cons a b ih => simp [times,ev,ih];ring

@[simp] lemma ev_power (x : ℚ) (p : P) (i : ℕ) : ev x (power p i) = ev x p ^ i := by
  induction i with
  | zero => simp [power]
  | succ i ih => simp [power,ih,pow_succ]

def mirror : P → P
  | [] => []
  | a::b => plus [a] (times [1/60,-1] (mirror b))

lemma ev_mirror (x : ℚ) (p : P) : ev x (mirror p) = ev (1/60-x) p := by
  induction p with
  | nil => rfl
  | cons a b ih =>
    rw [mirror,ev_plus,ev_const,ev_times,ih]
    simp only [ev]
    ring

def lower : P → ℚ
  | [] => 0
  | a::b => a + min 0 (lower b/60)

lemma lower_ok {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ 1/60) (p : P) :
    lower p ≤ ev x p := by
  induction p with
  | nil => simp [ev,lower]
  | cons a b ih =>
    rw [ev,lower]
    apply add_le_add le_rfl
    apply le_trans _ (mul_le_mul_of_nonneg_left ih hx)
    rcases le_total 0 (lower b) with h|h
    · exact (min_le_left _ _).trans (mul_nonneg hx h)
    · exact (min_le_right _ _).trans (by linarith [mul_le_mul_of_nonpos_right hx' h])

/-- A zero constant term allows a factor q to be removed. Otherwise bound the
polynomial from below in q or in the reflected variable 1/60 - q. -/
def positive : P → Bool
  | [] => false
  | a::b => if a=0 then decide (0 < lower b) else
    decide (0 < lower (a::b)) || decide (0 < lower (mirror (a::b)))

lemma valid {p : P} {x : ℚ} (hx : 0 < x) (hx' : x ≤ 1/60)
    (h : positive p = true) : 0 < ev x p := by
  cases p with
  | nil => simp [positive] at h
  | cons a b =>
    rw [positive] at h
    split at h
    · subst a
      rw [ev,zero_add]
      exact mul_pos hx ((of_decide_eq_true h).trans_le (lower_ok hx.le hx' _))
    · rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
      rcases h with h|h
      · exact h.trans_le (lower_ok hx.le hx' _)
      · have he := h.trans_le (lower_ok (sub_nonneg.mpr hx') (by linarith) _)
        rwa [ev_mirror,sub_sub_cancel] at he

def dotP (f g : ℕ → P) (k : ℕ) :=
  (List.range (k+1)).foldl (fun p i => plus p (times (f i) (g (k-i)))) []

lemma dotP_eval (x : ℚ) (f g : ℕ → P) (k : ℕ) :
    ev x (dotP f g k) = dot (fun i => ev x (f i)) (fun i => ev x (g i)) k := by
  have h (n : ℕ) : ev x ((List.range n).foldl (fun p i =>
      plus p (times (f i) (g (k-i)))) []) =
      ∑ i ∈ range n, ev x (f i)*ev x (g (k-i)) := by
    induction n with
    | zero => simp [ev]
    | succ n ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,
        List.foldl_nil,ev_plus,ev_times,ih,sum_range_succ]
  exact h (k+1)

def D (j : ℕ) := [1,-(j:ℚ)]

def input (j i : ℕ) : P :=
  let digit := if j=3 then (if i%2=0 then [1] else [0])
    else if i%2=0 then minus [1] (scale ((↑(i/2):ℚ)+if j ≤ i/2 then 1 else 0) [0,1])
    else scale ((↑(i/2):ℚ)+1) [0,1]
  times (power (scale (-1) (D j)) i) digit

def num (j : ℕ) : ℕ → P
  | 0 => [1]
  | 1 => if j=3 then [-1] else scale (-1) (D j)
  | 2 => scale (-1) (power (D j) 2)
  | 3 => if j=3 then power (D j) 2 else power (D j) 3
  | _+4 => [0]

def coef (j i : ℕ) := minus (dotP (input j) (num j) i) (num j (i+1))

@[simp] lemma D_eval (q : ℚ) (j : ℕ) : ev q (D j) = dval q j := by
  simp [D,ev,dval];ring

@[simp] lemma input_eval (q : ℚ) (j i : ℕ) : ev q (input j i) = raw q j i := by
  unfold input raw digit
  dsimp only
  split_ifs <;> simp

@[simp] lemma num_eval (q : ℚ) (j i : ℕ) : ev q (num j i) = numer q j i := by
  match i with
  | 0 | 1 | 2 | 3 | _+4 => by_cases h : j = 3 <;> simp [num,numer,h]

@[simp] lemma coef_eval (q : ℚ) (j i : ℕ) : ev q (coef j i) = lag q j i := by
  simp only [coef,ev_minus,dotP_eval,input_eval,num_eval,lag,err]

def coeffs (j : ℕ) : ℕ → List P
  | 0 => [[1]]
  | k+1 =>
    let v := coeffs j k
    v ++ [dotP (input j) (fun i => v.getD i []) k]

lemma coeffs_length (j n : ℕ) : (coeffs j n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coeffs,ih]

lemma read_eval (q : ℚ) (j n i : ℕ) (hi : i ≤ n) :
    ev q ((coeffs j n).getD i []) = model q j i := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by omega
    subst i
    change ev q [1] = atQ 0 (gen (raw q j))
    rw [ev_const,gen_zero]
  | succ n ih =>
    rw [coeffs,List.getD_eq_getElem?_getD]
    by_cases h : i ≤ n
    · rw [List.getElem?_append_left (by rw [coeffs_length];omega)]
      exact ih i h
    · have e : i = n+1 := by omega
      subst i
      rw [List.getElem?_append_right (by rw [coeffs_length]),coeffs_length,Nat.sub_self]
      change ev q (dotP (input j) (fun i => (coeffs j n).getD i []) n) =
        atQ (n+1) (gen (raw q j))
      rw [dotP_eval,gen_step]
      exact dot_congr (fun i _ => input_eval _ _ _) (fun i hi => ih i hi)

end Cert

/-! ## Propagation of five consecutive growth inequalities by a factored recurrence -/

def factor (r : Seq) (R : ℚ) : Seq
  | 0 => r 0 - R
  | i+1 => R * factor r R i + r (i+1)

def Seeds (g : Seq) (s : ℕ) (c R : ℚ) :=
  c < g s ∧ ∀ i, i < 5 → R * g (s+i) < g (s+i+1)

/-- Telescope the recurrence against the differences g(i+1) - R*g(i). -/
lemma cone {r g : Seq} {s : ℕ} {c R : ℚ}
    (hc : 0 ≤ c) (hR : 1 ≤ R) (hr : ∀ i, i < 6 → 0 < factor r R i)
    (h : Seeds g s c R) (hop : ∀ k, s ≤ k → 0 ≤ op r g k) :
    ∀ i, s ≤ i → c < g i ∧ R*g i < g (i+1) := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hp : c < g i := by
      rcases eq_or_lt_of_le hi with he|he
      · exact he ▸ h.1
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      obtain ⟨a,b⟩ := ih k (by omega) (by omega)
      exact (a.trans_le (le_mul_of_one_le_left (hc.trans a.le) hR)).trans b
    refine ⟨hp, ?_⟩
    by_cases hb : i < s+5
    · simpa only [Nat.add_sub_of_le hi] using h.2 (i-s) (by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ i by omega)
    have hdiff (j l : ℕ) (hj : j < 6) (hl : l < 5) :
        0 < factor r R j * (g (k+l+1) - R*g (k+l)) :=
      mul_pos (hr j hj) (sub_pos.mpr (ih (k+l) (by omega) (by omega)).2)
    have last := mul_pos (hr 5 (by decide)) (hc.trans_lt (ih k (by omega) (by omega)).1)
    have ident :
        g (k+6) - R * g (k+5) = op r g k +
          factor r R 0 * (g (k+5)-R*g (k+4)) +
          factor r R 1 * (g (k+4)-R*g (k+3)) +
          factor r R 2 * (g (k+3)-R*g (k+2)) +
          factor r R 3 * (g (k+2)-R*g (k+1)) +
          factor r R 4 * (g (k+1)-R*g k) + factor r R 5 * g k := by
      simp only [factor,op]
      ring
    apply sub_pos.mp
    rw [ident]
    exact add_pos (add_pos (add_pos (add_pos (add_pos (add_pos_of_nonneg_of_pos
      (hop k (by omega)) (hdiff 0 4 (by decide) (by decide)))
      (hdiff 1 3 (by decide) (by decide))) (hdiff 2 2 (by decide) (by decide)))
      (hdiff 3 1 (by decide) (by decide))) (hdiff 4 0 (by decide) (by decide))) last

def cg (q : ℚ) (j : ℕ) (k : ℕ) :=
  model q j (k+2) - dval q j ^ 2 * model q j k

def diff (q : ℚ) (j : ℕ) (k : ℕ) := model q 0 k - model q j k
def force (q : ℚ) (j : ℕ) := op (lag q j) (model q 0)

lemma cg_rec (q : ℚ) {j : ℕ} (hj : j ≤ 2) (k : ℕ) :
    op (lag q j) (cg q j) k = 0 := by
  have h1 := model_rec q (show j ≤ 3 by omega) (k+2)
  have h2 := model_rec q (show j ≤ 3 by omega) k
  unfold op cg
  unfold op at h1 h2
  linear_combination h1 - dval q j ^ 2 * h2

lemma diff_rec (q : ℚ) {j : ℕ} (hj : j ≤ 3) (k : ℕ) :
    op (lag q j) (diff q j) k = force q j k := by
  have h := model_rec q hj k
  unfold force op diff
  unfold op at h
  linear_combination -h

lemma op_commute (r s g : Seq) (k : ℕ) :
    op r (op s g) k = op s (op r g) k := by
  unfold op
  ring

lemma force_rec (q : ℚ) (j k : ℕ) :
    op (lag q 0) (force q j) k = 0 := by
  rw [force, op_commute]
  have h : op (lag q 0) (model q 0) = fun _ => 0 := funext (model_rec q (by decide))
  rw [h]
  simp [op]

/-- This sharper growth factor bridges the gap between orders 10 and 60. -/
def fast : ℚ := 198/125
def startMin : ℚ := growth^60 / fast^50

structure ValidAt (q : ℚ) : Prop where
  factors : ∀ j, j ≤ 3 → ∀ i, i < 6 → 0 < factor (lag q j) (3/2) i
  early : ∀ j, j ≤ 2 → ∀ k, k < 3 → 1/3 < cg q j (k+1)
  cgSeed : ∀ j, j ≤ 2 → Seeds (cg q j) 4 (1/3) (3/2)
  diffSeed : ∀ j, 1 ≤ j → j ≤ 3 → Seeds (diff q j) 8 0 (3/2)
  forceSeed : ∀ j, 1 ≤ j → j ≤ 3 → Seeds (force q j) 4 0 (3/2)
  base : startMin < model q 0 10
  speed : ∀ k, k < 2 → fast * model q 0 (8+k) < model q 0 (8+k+1)

/-! ## Finite polynomial certificates for the recurrence coefficients and initial values -/

namespace Cert

def pol (j k : ℕ) := (coeffs j k).getD k []

def cgP (j k : ℕ) :=
  minus (pol j (k+2)) (times (power (D j) 2) (pol j k))

def diffP (j k : ℕ) := minus (pol 0 k) (pol j k)

def forceP (j k : ℕ) :=
  minus (pol 0 (k+6)) (dotP (coef j) (fun i => pol 0 (k+i)) 5)

def factorsP (j : ℕ) : ℕ → P
  | 0 => minus (coef j 0) [3/2]
  | k+1 => plus (scale (3/2) (factorsP j k)) (coef j (k+1))

@[simp] lemma eval_pol (q : ℚ) (j k : ℕ) : ev q (pol j k) = model q j k :=
  read_eval _ _ _ _ le_rfl

lemma eval_cg (q : ℚ) (j k : ℕ) : ev q (cgP j k) = cg q j k := by
  simp only [cgP, ev_minus,eval_pol, ev_times, ev_power,D_eval,cg]

lemma eval_diff (q : ℚ) (j k : ℕ) : ev q (diffP j k) = diff q j k := by
  simp [diffP,diff]

lemma eval_force (q : ℚ) (j k : ℕ) : ev q (forceP j k) = force q j k := by
  simp [forceP,dotP_eval,force,op,dot,sum_range_succ]

lemma eval_factor (q : ℚ) (j k : ℕ) : ev q (factorsP j k) = factor (lag q j) (3/2) k := by
  induction k with
  | zero => simp [factor,factorsP]
  | succ k ih => simp [factor,factorsP,ih]

def checkSeed (f : ℕ → P) (s : ℕ) (c : ℚ) :=
  positive (minus (f s) [c]) &&
    (List.range 5).all (fun k => positive (minus (f (s+k+1)) (scale (3/2) (f (s+k)))))

lemma seed_ok {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60)
    {f : ℕ → P} {g : Seq} {s : ℕ} {c : ℚ} (e : ∀ k, ev q (f k) = g k)
    (h : checkSeed f s c = true) : Seeds g s c (3/2) := by
  simp only [checkSeed,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  refine ⟨?_,fun k hk => ?_⟩
  · simpa only [ev_minus,ev_const,e,sub_pos] using valid hq hu h.1
  · simpa only [ev_minus,ev_scale,e,sub_pos] using valid hq hu (h.2 k hk)

def allChecks : Bool :=
  (List.range 4).all (fun j => (List.range 6).all (fun k => positive (factorsP j k))) &&
  (List.range 3).all (fun j => (List.range 3).all
    (fun k => positive (minus (cgP j (k+1)) [1/3]))) &&
  (List.range 3).all (fun j => checkSeed (cgP j) 4 (1/3)) &&
  (List.range 4).all (fun j => if j=0 then true else checkSeed (diffP j) 8 0) &&
  (List.range 4).all (fun j => if j=0 then true else checkSeed (forceP j) 4 0) &&
  positive (minus (pol 0 10) [startMin]) &&
  (List.range 2).all (fun k => positive (minus (pol 0 (8+k+1)) (scale fast (pol 0 (8+k)))))

theorem all_pass : allChecks = true := by native_decide

theorem valid_at {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) : ValidAt q := by
  have test := all_pass
  simp only [allChecks,Bool.and_eq_true,List.all_eq_true,List.mem_range] at test
  obtain ⟨⟨⟨⟨⟨⟨af,ac⟩,as⟩,ad⟩,ar⟩,ab⟩,ah⟩ := test
  constructor
  · intro j hj i hi
    rw [← eval_factor]; exact valid hq hu (af j (by omega) i hi)
  · intro j hj i hi
    simpa only [ev_minus,ev_const,eval_cg,sub_pos] using valid hq hu (ac j (by omega) i hi)
  · intro j hj
    exact seed_ok hq hu (eval_cg q j) (as j (by omega))
  · intro j h0 hj
    apply seed_ok hq hu (eval_diff q j)
    simpa only [if_neg (show j≠0 by omega)] using ad j (by omega)
  · intro j h0 hj
    apply seed_ok hq hu (eval_force q j)
    simpa only [if_neg (show j≠0 by omega)] using ar j (by omega)
  · simpa only [ev_minus,eval_pol,ev_const,sub_pos] using valid hq hu ab
  · intro k hk
    simpa only [ev_minus,eval_pol,ev_scale,sub_pos] using valid hq hu (ah k hk)

end Cert

/-! ## Bounds for all orders n ≥ 60, including strict separation from the envelope -/

lemma model_diff {q : ℚ} (v : ValidAt q) {j k : ℕ} (h0 : 1 ≤ j) (hj : j ≤ 3)
    (hk : 8 ≤ k) : model q j k < model q 0 k := by
  have hf := cone (by norm_num) (by norm_num) (v.factors 0 (by decide))
    (v.forceSeed j h0 hj) (fun i _ => (force_rec q j i).ge)
  have hd := cone (by norm_num) (by norm_num) (v.factors j hj) (v.diffSeed j h0 hj)
    (fun i hi => (hf i (by omega)).1.le.trans (diff_rec q hj i).ge)
  exact sub_pos.mp (hd k hk).1

lemma model_three (q : ℚ) (n : ℕ) : model q 3 n = fib (dval q 3) n := by
  have h (k : ℕ) : model q 3 (k+1) =
      ∑ i ∈ range (k+1), raw q 3 i * model q 3 (k-i) := gen_step _ k
  have hz : model q 3 0 = 1 := gen_zero _
  have he (i : ℕ) : raw q 3 (i+2) = (dval q 3)^2 * raw q 3 i := by
    simp only [raw,pow_add, digit,if_true,show (i+2)%2=i%2 by omega]
    ring
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact hz
    | 1 => rw [h]; norm_num [fib,raw,digit,hz]
    | 2 => rw [h]; norm_num [sum_range_succ,fib,raw,digit,hz,ih 1 (by omega)]
    | n+3 =>
      rw [h,fib,← ih (n+2) (by omega),← ih (n+1) (by omega)]
      rw [sum_range_succ',sum_range_succ',h n,mul_sum]
      have a : raw q 3 0 = 1 := by norm_num [raw,digit]
      have b : raw q 3 1 = 0 := by norm_num [raw,digit]
      simp only [a,b,zero_mul,one_mul,add_zero,Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [he]
      simp [mul_assoc]

lemma model_good {n j : ℕ} (hn : 60 ≤ n) (hj : j ≤ 2)
    (hu : qn n ≤ 1/60) (v : ValidAt (qn n)) :
    Good n (qn n) (dn n j) (gen (alt n j)) := by
  have hq := qnpos n
  have h1 : atQ 1 (gen (alt n j)) = raw (qn n) j 0 := by
    rw [g_one]; exact alt_eq (by omega) hj (by omega)
  have h2 : atQ 2 (gen (alt n j)) =
      raw (qn n) j 0 * raw (qn n) j 0 + raw (qn n) j 1 := by
    rw [gen_step _ 1]
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      gen_zero,mul_one,h1,alt_eq (by omega : 10 ≤ n) hj (by omega : 0 < n),
      alt_eq (by omega : 10 ≤ n) hj (by omega : 1 < n)]
  refine ⟨gen_zero _,?_,?_,?_⟩
  · rw [h1]
    interval_cases j <;> norm_num [raw,digit] <;> linarith
  · rw [h2,dn_eq (by omega)]
    interval_cases j <;> norm_num [raw,digit,dval] <;> nlinarith
  · intro k hk
    rw [model_eq (by omega) hj _ hk,model_eq (by omega) hj _ (by omega),dn_eq (by omega)]
    suffices h : 1/3 < cg (qn n) j (k+1) from lt_trans (by linarith) h
    by_cases he : k < 3
    · exact v.early j hj k he
    · exact (cone (by norm_num) (by norm_num) (v.factors j (by omega))
        (v.cgSeed j hj) (fun i _ => (cg_rec _ hj i).ge) (k+1) (by omega)).1

lemma base_lags (q : ℚ) :
    lag q 0 0 = 2-q ∧ lag q 0 1 = 0 ∧ lag q 0 2 = -1 ∧
    lag q 0 3 = 0 ∧ lag q 0 4 = 0 ∧ lag q 0 5 = 0 := by
  norm_num [lag,err,dot,raw,numer,dval,digit,sum_range_succ]
  ring_nf
  simp

lemma base_step (q : ℚ) (i : ℕ) (hi : 3 ≤ i) :
    model q 0 (i+3) = (2-q)*model q 0 (i+2) - model q 0 i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := base_lags q
  have h := model_rec q (by decide : 0 ≤ 3) k
  rw [op,e0,e1,e2,e3,e4,e5] at h
  linarith

lemma model_fast {q : ℚ} (hu : q ≤ 1/60) (v : ValidAt q) (k : ℕ) (hk : 8 ≤ k) :
    fast * model q 0 k < model q 0 (k+1) := by
  have fp : 0 < fast := by norm_num [fast]
  have hp (i : ℕ) (hi : 10 ≤ i) : 0 < model q 0 i := by
    exact (fib_pos (dval q 3) _).trans (by rw [← model_three];exact model_diff v (by decide) (by decide) (by omega))
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 10
    · simpa only [Nat.add_sub_of_le hk] using v.speed (k-8) (by omega)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    have he := ih i (by omega) (by omega)
    have hf := ih (i+1) (by omega) (by omega)
    have hc : fast^2 * (2-q-fast) ≥ 1 := by unfold fast; linarith
    have ht := mul_le_mul_of_nonneg_right hc (hp (i+2) (by omega)).le
    rw [base_step q i (by omega)]
    apply lt_of_mul_lt_mul_left _ (pow_nonneg fp.le 2)
    linarith [mul_lt_mul_of_pos_left he fp]

lemma beats_growth {q : ℚ} (hu : q ≤ 1/60) (v : ValidAt q) (n : ℕ) (hn : 60 ≤ n) :
    growth^n < model q 0 n := by
  have fp : 0 < fast := by norm_num [fast]
  have h (k : ℕ) : fast^k * startMin < model q 0 (10+k) := by
    induction k with
    | zero => simpa using v.base
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_lt_mul_of_pos_left ih fp).trans (model_fast hu v _ (by omega))
  induction n, hn using Nat.le_induction with
  | base =>
    have e : fast^50 * startMin = growth^60 := by rw [startMin]; field_simp
    exact e ▸ h 50
  | succ n hn ih =>
    rw [pow_succ']
    exact (mul_lt_mul_of_pos_left ih (by norm_num [growth])).trans_le
      ((mul_le_mul_of_nonneg_right (show growth ≤ fast by norm_num [growth,fast])
        ((pow_nonneg (by norm_num [growth]) n : 0 ≤ growth^n).trans ih.le)).trans (model_fast hu v _ (by omega)).le)

lemma winner_zero {n : ℕ} (hn : 11 ≤ n) : winner n = 0 := if_neg (by omega)

lemma target_model {n : ℕ} (hn : 11 ≤ n) : target n = model (qn n) 0 n := by
  rw [target_eq,winner_zero hn,model_eq (by omega) (by decide) n le_rfl]

theorem large_bounds {n : ℕ} (hn : 60 ≤ n) : Bounds n := by
  have hu : qn n ≤ 1/60 := by
    have h : (60:ℚ) ≤ n := by exact_mod_cast hn
    nlinarith [qscale n,qnpos n,mul_le_mul_of_nonneg_right h (qnpos n).le]
  have v := Cert.valid_at (qnpos n) hu
  have ht := target_model (by omega : 11 ≤ n)
  constructor
  · rw [ht,dn_eq (by omega),← model_three]
    exact model_diff v (by decide) (by decide) (by omega)
  · exact fun _ hj => model_good hn hj hu v
  · intro j hj he
    rw [winner_zero (by omega)] at he
    rw [ht,model_eq (by omega) hj n le_rfl]
    exact model_diff v (by omega) (by omega) (by omega)
  · intro j _ a ha
    rcases uniform_ok hn (code_inside ha) with hs|hs
    · exact Or.inl hs
    · right
      rw [ht]
      exact lt_of_le_of_lt hs (beats_growth hu v n hn)

theorem bounds {n : ℕ} (hn : 10 ≤ n) : Bounds n := by
  rcases lt_or_ge n 60 with h|h
  · exact finite_bounds hn h
  · exact large_bounds h

/-! ## The coefficient formula, existence, and uniqueness -/

/-- The normalized power series in Liu's formula. -/
def liu (q : ℚ) : Series :=
  (1-X)^2 * (1+X) * (1 - C ℚ (2-q)*X + X^3)⁻¹

lemma liu_series (q : ℚ) : gen (raw q 0) = liu q := by
  let G := gen (raw q 0)
  let K : Series := 1 - C ℚ (2-q)*X + X^3
  have eq : G = PowerSeries.mk (numer q 0) + ker (lag q 0)*G := by
    apply PowerSeries.ext
    intro i
    cases i with
    | zero =>
      rw [map_add,coeff_mk, show coeff ℚ 0 G = 1 from gen_zero _]
      simp [numer,ker,coeff_zero_eq_constantCoeff]
    | succ k =>
      rw [map_add,coeff_mk,kern_mul]
      exact residual (raw q 0) (numer q 0) (by rfl) k
  have num : PowerSeries.mk (numer q 0) = (1-X)^2 * (1+X) := by
    rw [show (1-X : Series)^2 * (1+X) = 1-X-X^2+X^3 by ring]
    apply PowerSeries.ext
    intro i
    rw [coeff_mk,map_add,map_sub,map_sub,coeff_one,coeff_X,coeff_X_pow,coeff_X_pow]
    match i with
    | 0 | 1 | 2 | 3 => norm_num [numer,dval]
    | k+4 => simp [numer,show k+4 ≠ 3 by omega,show k+4 ≠ 2 by omega]
  have den : ker (lag q 0) = C ℚ (2-q)*X - X^3 := by
    apply PowerSeries.ext
    intro k
    obtain ⟨e0,e1,e2,e3,e4,e5⟩ := base_lags q
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff,ker]
    | succ i =>
      rw [ker,← pow_one (X : Series),coeff_mul_X_pow,coeff_mk,map_sub,coeff_C_mul,pow_one,
        coeff_X,coeff_X_pow]
      by_cases h : i < 6
      · interval_cases i <;> norm_num [e0,e1,e2,e3,e4,e5]
      · rw [lag_zero (by decide) _ _ (by omega)]
        simp [show i+1 ≠ 3 by omega,show i+1 ≠ 1 by omega,show i ≠ 0 by omega]
  rw [num,den] at eq
  have h : G*K = (1-X)^2*(1+X) := by
    unfold K
    linear_combination eq
  have hK : constantCoeff ℚ K ≠ 0 := by simp [K]
  unfold liu
  rw [← h,mul_assoc,PowerSeries.mul_inv_cancel _ hK,mul_one]

def solution (n : ℕ) : ℚ :=
  ((n:ℚ)+1)^n * atQ n (liu (1/((n:ℚ)+1)))

theorem coefficient_formula {n : ℕ} (hn : 11 ≤ n) :
    value n (n+1) (zig n 0) = solution n := by
  have e := target_value n
  rw [winner_zero hn,Nat.sub_zero] at e
  rw [target_model hn,model,liu_series] at e
  unfold solution
  rw [show 1/((n:ℚ)+1) = qn n by rfl,e,← mul_assoc,← mul_pow,qscale,one_pow,one_mul]

/-- The precise row construction, without a skipped-digit parameter. -/
def alternating (n i : ℕ) := if i%2 = 0 then n-i/2 else i/2+1

lemma zig_zero (n : ℕ) : zig n 0 = alternating n := by
  funext i
  simp only [zig,alternating, Nat.zero_le,if_true]
  split <;> omega

theorem attained {n : ℕ} (hn : 11 ≤ n) :
    Legal n (n+1) (alternating n) ∧ value n (n+1) (alternating n) = solution n := by
  rw [← zig_zero]
  exact ⟨legal_zig (n:=n) (j:=0) (by omega) (by decide), coefficient_formula hn⟩

/-- Every feasible row is bounded by Liu's coefficient formula. Equality holds
exactly at the stated subdiagonal and row, restricted to the matrix indices. -/
theorem unique_maximum {n b : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n b a) :
    value n b a ≤ solution n ∧ (value n b a = solution n ↔
      b = n+1 ∧ ∀ i, i < n → a i = alternating n i) := by
  have ht := (attained hn).2
  by_cases h : OptimalRow n b a
  · rw [OptimalRow,winner_zero hn,Nat.sub_zero,zig_zero] at h
    have e : value n b a = solution n := by
      rw [← ht,h.1]
      unfold value det
      congr 1
      ext i j
      simp only [A403325.ht,Matrix.of_apply, h.2 (j.val-i.val) (by omega)]
    exact ⟨e.le,iff_of_true e h⟩
  · have hs := reduce_max (by omega) (bounds (by omega)) ha h
    rw [winner_zero hn,Nat.sub_zero,zig_zero,ht] at hs
    rw [OptimalRow,winner_zero hn,Nat.sub_zero,zig_zero] at h
    exact ⟨hs.le,iff_of_false hs.ne h⟩

#print axioms order_ten
#print axioms coefficient_formula
#print axioms attained
#print axioms unique_maximum
end A403325
end
