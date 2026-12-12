import Mathlib.Data.Complex.Norm
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Unit-circle zeros of the row polynomials in OEIS A202674

Conjecture of Peter Bala, 7 December 2026, https://oeis.org/A202674.
The statement and indexing follow the formula and examples of that entry
(Clark Kimberling, OEIS Foundation Inc., CC BY-SA 4.0). Proof developed and formalized with OpenAI GPT assistance.
Lean 4.19.0 and Mathlib v4.19.0. Run with `lake env lean A202674.lean`
from a matching Mathlib project. The final theorem is `A202674.unit_circle`.
-/

open Finset Complex
noncomputable section
namespace A202674

/-- With zero-based indices, entry i j is T(i+1,j+1) in the OEIS formula. -/
def entry (i j : ℕ) : ℂ :=
  ∑ r ∈ range (min i j + 1),
    (2 * ((i : ℂ) - r) + 1) * (2 * ((j : ℂ) - r) + 1)

/-- The n-th antidiagonal, starting with row 0. -/
def row (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), entry (n - k) k * z ^ k

/- On either half of a row the coefficients are cubic in the distance
   from the nearer endpoint. -/
private def cubic (n k : ℂ) : ℂ :=
  2 * (n - 2*k) * (k+1)^2 + (k+1) * (4*(k+1)^2 - 1) / 3

private lemma half_sum (d : ℂ) (k : ℕ) :
    (∑ j ∈ range (k+1), (2*(d+j)+1) * (2*(j : ℂ)+1)) =
      cubic (d + 2*k) k := by
  induction k with
  | zero =>
    simp [cubic]
    ring
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    unfold cubic
    ring

private lemma entry_left {i j : ℕ} (h : j ≤ i) :
    entry i j = cubic ((i : ℂ) + j) j := by
  unfold entry
  rw [min_eq_right h, ← sum_range_reflect]
  have hsum := half_sum ((i : ℂ) - j) j
  rw [show (i : ℂ) - j + 2*j = i + (j : ℂ) by ring] at hsum
  rw [← hsum]
  refine sum_congr rfl ?_
  intro r hr
  have hle : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [Nat.add_sub_cancel, Nat.cast_sub hle]
  ring

private lemma coeff (n k : ℕ) (hk : k ≤ n) :
    entry (n-k) k = cubic n (min k (n-k) : ℕ) := by
  rcases le_total k (n-k) with h | h
  · rw [min_eq_left h, entry_left h, Nat.cast_sub hk, sub_add_cancel]
  · have symm : entry (n-k) k = entry k (n-k) := by
      simp only [entry, min_comm (n-k) k, mul_comm]
    rw [min_eq_right h, symm, entry_left h, Nat.cast_sub hk,
      show (k : ℂ) + ((n : ℂ) - k) = n by ring]

/- A finite-difference antiderivative for both halves.
   For step s the fourth difference of the cubic vanishes. -/
private def primitive (n x s z : ℂ) : ℂ :=
  (z-1)^3 * cubic n x -
  z*(z-1)^2 * (cubic n (x+s) - cubic n x) +
  z^2*(z-1) * (cubic n (x+2*s) - 2*cubic n (x+s) + cubic n x) -
  z^3 * (cubic n (x+3*s) - 3*cubic n (x+2*s) + 3*cubic n (x+s) - cubic n x)

set_option maxHeartbeats 2000000 in
private lemma step (n x s z : ℂ) :
    z * primitive n (x+s) s z - primitive n x s z = (z-1)^4 * cubic n x := by
  unfold primitive cubic
  ring

/-- Splitting at p+1 leaves p+1 terms on the left and q on the right. -/
private lemma telescope (p q : ℕ) (hp : p ≤ q) (hq : q ≤ p+1) (z : ℂ) :
    (z-1)^4 * row (p+q) z =
      (z^(p+1) * primitive (p+q : ℕ) (p+1 : ℕ) 1 z -
        primitive (p+q : ℕ) 0 1 z) +
      (z^(p+1+q) * primitive (p+q : ℕ) (-1) (-1) z -
        z^(p+1) * primitive (p+q : ℕ) ((q : ℂ)-1) (-1) z) := by
  unfold row
  rw [show p+q+1 = p+1+q by omega, sum_range_add, mul_add]
  congr 1
  · let F (k : ℕ) := z^k * primitive (p+q : ℕ) k 1 z
    have ht := sum_range_sub F (p+1)
    simp only [F, pow_zero, one_mul, Nat.cast_zero] at ht
    rw [← ht, mul_sum]
    refine sum_congr rfl ?_
    intro k hk
    have h := mem_range.mp hk
    rw [coeff _ _ (by omega), min_eq_left (by omega), Nat.cast_add k 1, Nat.cast_one, pow_succ]
    linear_combination -z^k * step (p+q : ℕ) k 1 z
  · let F (j : ℕ) := z^(p+1+j) * primitive (p+q : ℕ) ((q : ℂ)-1-j) (-1) z
    have ht := sum_range_sub F q
    simp only [F, Nat.add_zero, Nat.cast_zero, sub_zero,
      show (q : ℂ) - 1 - q = -1 by ring] at ht
    rw [← ht, mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    have h := mem_range.mp hj
    rw [coeff _ _ (by omega), min_eq_right (by omega), Nat.cast_sub (by omega)]
    rw [show ((↑(p+q : ℕ) : ℂ) - ↑(p+1+j : ℕ)) = (q : ℂ)-1-j by push_cast; ring]
    rw [← Nat.add_assoc (p+1) j 1, pow_succ z (p+1+j), Nat.cast_add j 1, Nat.cast_one,
      show (q : ℂ)-1-(j+1) = (q : ℂ)-1-j+(-1) by ring]
    linear_combination -z^(p+1+j) * step (p+q : ℕ) ((q : ℂ)-1-j) (-1) z

private def numerator (u v : ℕ) (z : ℂ) : ℂ :=
  ((z-1)^2 - 4*(z+1)^2) * (z^u-1) * (z^v-1) +
  2 * (z-1)*(z+1) * (u*(z^u+1)*(z^v-1) + v*(z^v+1)*(z^u-1))

set_option maxHeartbeats 4000000 in
private lemma closed_form (p q : ℕ) (hp : p ≤ q) (hq : q ≤ p+1) (z : ℂ) :
    (z-1)^4 * row (p+q) z = numerator (p+1) (q+1) z := by
  rw [telescope p q hp hq]
  unfold numerator primitive cubic
  rcases show q = p ∨ q = p+1 by omega with rfl | rfl <;>
    push_cast <;> simp only [pow_add, pow_one] <;> ring

/- The real-part estimate. This avoids factoring complex polynomials. -/
private lemma geom_bound (z : ℂ) (m : ℕ) :
    normSq (∑ i ∈ range m, z^i) ≤ (m : ℝ) * ∑ i ∈ range m, (normSq z)^i := by
  have h := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ)) (fun i => ‖z^i‖)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (range m) (fun i => z^i)) 2).trans ?_
  simpa only [← normSq_eq_norm_sq, map_pow] using h

private lemma pow_sub_ne {z : ℂ} (hz : normSq z ≠ 1) {m : ℕ} (hm : 0 < m) :
    z^m - 1 ≠ 0 := by
  intro h
  have he := congrArg normSq (sub_eq_zero.mp h)
  rw [map_pow, map_one] at he
  rcases lt_or_gt_of_ne hz with hl | hg
  · exact (pow_lt_one₀ (normSq_nonneg z) hl hm.ne').ne he
  · exact (one_lt_pow₀ hg hm.ne').ne' he

private def cayley (w : ℂ) : ℂ := (w+1)/(w-1)

private lemma cayley_re (w : ℂ) :
    (cayley w).re = (normSq w - 1) / normSq (w-1) := by
  rw [cayley, div_re, ← add_div, normSq_apply w]
  simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
  ring

private def correction (m : ℕ) (z : ℂ) : ℂ := (m : ℂ) * cayley (z^m) - cayley z

private lemma correction_sign {z : ℂ} (hz : normSq z ≠ 1) {m : ℕ} (hm : 0 < m) :
    0 ≤ (normSq z - 1) * (correction m z).re := by
  have h1 : 0 < normSq (z-1) := normSq_pos.mpr (by simpa using pow_sub_ne hz Nat.one_pos)
  have hm' := normSq_pos.mpr (pow_sub_ne hz hm)
  have hbound := mul_le_mul_of_nonneg_right (geom_bound z m) h1.le
  rw [← map_mul, geom_sum_mul] at hbound
  have hratio : 0 ≤ ((m : ℝ) * ∑ i ∈ range m, (normSq z)^i) / normSq (z^m-1)
      - 1 / normSq (z-1) := by
    rw [sub_nonneg, div_le_div_iff₀ h1 hm', one_mul]
    exact hbound
  rw [correction, sub_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero,
      cayley_re, cayley_re, map_pow, ← geom_sum_mul (normSq z) m]
  convert mul_nonneg (sq_nonneg (normSq z - 1)) hratio using 1
  ring

private def test (u v : ℕ) (z : ℂ) : ℂ :=
  (z-1)/(z+1) + 2 * (correction u z + correction v z)

private lemma test_ne {z : ℂ} (hz : normSq z ≠ 1) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    test u v z ≠ 0 := by
  have hp : 0 < normSq (z+1) := by
    apply normSq_pos.mpr
    intro h
    apply hz
    rw [eq_neg_of_add_eq_zero_left h, normSq_neg, map_one]
  have hreal : ((z-1)/(z+1)).re = (normSq z - 1) / normSq (z+1) := by
    rw [div_re, ← add_div, normSq_apply z]
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
    ring
  have hpos : 0 < (normSq z-1) * (test u v z).re := by
    rw [test, add_re, hreal, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_re]
    have hs := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz)) hp
    rw [sq, mul_div_assoc] at hs
    linarith only [hs, correction_sign hz hu, correction_sign hz hv]
  intro h
  simp [h] at hpos

private lemma numerator_ne {z : ℂ} (hz : normSq z ≠ 1) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) : numerator u v z ≠ 0 := by
  have h1 : z-1 ≠ 0 := by simpa using pow_sub_ne hz Nat.one_pos
  have hp : z+1 ≠ 0 := by
    intro h
    apply hz
    rw [eq_neg_of_add_eq_zero_left h, normSq_neg, map_one]
  have ha := pow_sub_ne hz hu
  have hb := pow_sub_ne hz hv
  have hid : numerator u v z =
      (z-1)*(z+1)*(z^u-1)*(z^v-1)*test u v z := by
    unfold numerator test correction cayley
    field_simp
    ring
  rw [hid]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 hp) ha) hb) (test_ne hz hu hv)

/-- Peter Bala's conjecture, for every row and every complex zero. -/
theorem unit_circle (n : ℕ) (z : ℂ) (h : row n z = 0) : ‖z‖ = 1 := by
  suffices hnorm : normSq z = 1 by simp [Complex.norm_def, hnorm]
  by_contra hz
  let p := n / 2
  let q := n - p
  have heq : p + q = n := by
    dsimp [p, q]
    omega
  have hp : p ≤ q := by
    dsimp [p, q]
    omega
  have hq : q ≤ p + 1 := by
    dsimp [p, q]
    omega
  have hf := closed_form p q hp hq z
  rw [heq, h, mul_zero] at hf
  exact numerator_ne hz (Nat.succ_pos p) (Nat.succ_pos q) hf.symm

#print axioms unit_circle

end A202674
