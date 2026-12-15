import A403329CofiniteCentralSeparation
import A403329CofiniteCentralFourier

/-! Deterministic part of the pairing estimate in the non-wrapping band. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ} {w : Weight} {u c : ℝ}

/-- Sum over ordered pairs, so the exponent has denominator 2n. -/
def pairSum (w : Weight) (n : ℕ) (u : ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, min (((n:ℝ)*u*(b w i-b w j))^2) 1

theorem pair_identity (w : Weight) (hn : 0 < n) :
    (∑ i ∈ range n, ∑ j ∈ range n, (b w i-b w j)^2) = 2*n*(T w n)^2 := by
  rw [sum_comm]
  simp_rw [T_shift w hn]
  have hs : ∑ i ∈ range n, (avg w n - b w i)^2 = T w n ^ 2 := by
    rw [T_sq]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,hs]
  ring

theorem pair_sum_lower (hw : StrictMono w) (hn : 2 ≤ n)
    {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ n*u) (hb : d*B w n ≤ 1) :
    (d*T w n)^2 ≤ pairSum w n u/(2*n) := by
  rw [le_div_iff₀ (by positivity),mul_pow,mul_assoc,mul_comm (T w n ^ 2),
    ← pair_identity w (by omega),pairSum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  apply le_min
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hu 2) (sq_nonneg _)
  have h (k : ℕ) (hk : k ∈ range n) : b w k ≤ B w n :=
    (b_strict hw).monotone (by have := mem_range.mp hk; omega)
  have ha : |b w i-b w j| ≤ B w n := abs_le.mpr
    ⟨by linarith [h j hj,b_nonneg hw i],by linarith [h i hi,b_nonneg hw j]⟩
  rw [← mul_pow, ← sq_abs,abs_mul,abs_of_nonneg hd]
  exact (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left ha hd).trans hb) 2).trans_eq
    (one_pow _)

theorem pair_exp_lower (hw : StrictMono w) (hn : 2 ≤ n)
    {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ n*u) (hb : d*B w n ≤ 1) (hc : 0 < c)
    (he : |phi w n (u*scale w n)| ≤ exp (-c * (pairSum w n u/(2*n)))) :
    |phi w n (u*scale w n)| * (d*T w n)^4 ≤ (2/c)^2 := by
  let t := d*T w n
  have hf : |phi w n (u*scale w n)| ≤ exp (-(c*t^2)) := by
    apply he.trans
    apply exp_le_exp.mpr
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (pair_sum_lower hw hn hd hu hb) hc.le)
  have hp : c*t^2/2 ≤ exp (c*t^2/2) := by linarith only [add_one_le_exp (c*t^2/2)]
  have hs := pow_le_pow_left₀ (show 0 ≤ c*t^2/2 by positivity) hp 2
  rw [sq (exp _), ← exp_add, add_halves] at hs
  apply (mul_le_mul_of_nonneg_right hf (show 0 ≤ t^4 by positivity)).trans
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg (2/c)))
  rw [← mul_pow, show 2/c*(c*t^2/2) = t^2 by field_simp; ring, ← pow_mul]

#print axioms pair_identity
#print axioms pair_sum_lower
#print axioms pair_exp_lower
end A403329Cofinite