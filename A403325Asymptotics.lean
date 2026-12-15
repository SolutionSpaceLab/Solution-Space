import A403325Classes
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Real.GoldenRatio
import Mathlib.Tactic.GCongr

/-!
# A403325 — asymptotics of the first gap and of the tie-free initial ranks

Hudi He. Developed with OpenAI Codex. Lean 4.19.0 and Mathlib v4.19.0.
Build A403325, A403325Gap, A403325ClassCert, and A403325Classes first.
The notation solution and secondValue matches unique_maximum and unique_second.

* maximum_error and relative_error give explicit first-order error bounds.
  absolute_asymptotic, relative_asymptotic and ratio_to_one state the limits.
  We normalize the original third-order recursion by powers of φ. Its first
  differences contract, and the linear combination Y tracks an exponential.
* Lcount counts values for which every position up to and including that value
  is unique. factorial_bound gives a finite sufficient condition for m! such
  places. all_orders and prime_orders give the two logarithmic lower limits.
  The proof shifts summands of the convolution J and uses a factorial bound
  from the exponential series.
-/

noncomputable section
namespace A403325
open PowerSeries Finset

namespace Rates
open Filter Topology goldenRatio

def u : ℝ := φ⁻¹
def t : ℝ := u^3
def D : ℝ := 1 - 2*t
def c : ℝ := 1 / Real.sqrt 5
def rate : ℝ := φ^2 / Real.sqrt 5
def Q (n : ℕ) : ℝ := (qn n : ℝ)

lemma qu (n : ℕ) : Q n = 1 / ((n:ℝ)+1) := by simp [Q,qn]
lemma qp (n : ℕ) : 0 < Q n := by rw [qu]; positivity
lemma qs (n : ℕ) : ((n:ℝ)+1)*Q n = 1 := by rw [qu];field_simp
lemma ql {n : ℕ} (hn : 11 ≤ n) : Q n ≤ 1/12 := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (q_upper hn)
  push_cast at h; exact h

lemma up : 0 < u := inv_pos.mpr gold_pos
lemma ul : u ≤ 1 := (inv_lt_one_of_one_lt₀ one_lt_gold).le
lemma u2 : u^2 = 1-u := by rw [u,inv_gold,neg_sq,goldConj_sq]; ring
lemma te : t = 2*u-1 := by rw [t,pow_succ,u2]; nlinarith [u2]
lemma tp : 0 < t := pow_pos up 3
lemma tl : t ≤ 1/4 := by
  rw [te]; nlinarith [u2,sq_nonneg (u-5/8)]
lemma dl : 1/2 ≤ D := by unfold D; linarith [tl]
lemma dp : 0 < D := by linarith [dl]
lemma cp : 0 < c := by unfold c; positivity
lemma cl : c ≤ 1 := by
  unfold c
  rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 5)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
lemma ct : D*c = t := by
  have h : Real.sqrt 5 = 2*u+1 := by rw [u,inv_gold,goldenConj]; ring
  rw [c,← mul_div_assoc,div_eq_iff (by positivity : Real.sqrt 5 ≠ 0),D,te,h]
  nlinarith [u2]
lemma rt : D*rate = u := by
  rw [rate,show φ^2 / Real.sqrt 5 = c*φ^2 by unfold c;ring,← mul_assoc,ct,t,u]
  field_simp [gold_ne_zero]
  ring
lemma rp : 0 < rate := by unfold rate;exact div_pos (pow_pos gold_pos _) (by positivity)
lemma rl : rate ≤ 2 := by nlinarith [rt,dl,rp,ul]

def A (n k : ℕ) : ℝ := (model (qn n) 0 k:ℝ) * u^k

lemma fib_bound (k : ℕ) : (fib 1 k:ℝ) ≤ φ^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [fib]
    | 1 => simpa [fib] using one_lt_gold.le
    | 2 => simp [fib,gold_pos.le]
    | k+3 =>
      rw [fib]
      push_cast
      linarith [ih (k+2) (by omega),ih (k+1) (by omega),gold_pow_sub_gold_pow (k+1)]

lemma a_bound {n : ℕ} (hn : 11 ≤ n) {k : ℕ} (hk : k ≤ n) : |A n k| ≤ 1 := by
  have h := (attained hn).1
  have hc := coarse (by norm_num : (0:ℚ) ≤ 1) le_rfl k
    (a:=code 1 (qn n) (alternating n)) (fun i hi => ⟨alternating n i * qn n,
      mul_nonneg (Nat.cast_nonneg _) (qnpos n).le,bounded n _ (h.upper _ (by omega)),rfl⟩)
  have he : |(model (qn n) 0 k:ℝ)| ≤ (fib 1 k:ℝ) := by
    rw [← model_eq (by omega) (by decide) _ hk,alt,dn_zero,zig_zero]
    exact_mod_cast hc
  rw [A,abs_mul,abs_of_pos (pow_pos up k)]
  apply (mul_le_mul_of_nonneg_right (he.trans (fib_bound _)) (pow_pos up k).le).trans
  rw [u,← mul_pow,mul_inv_cancel₀ gold_ne_zero,one_pow]

lemma early_base (q : ℚ) (i : ℕ) (hi : 1 ≤ i) :
    model q 0 (i+3) = (2-q)*model q 0 (i+2) - model q 0 i := by
  by_cases h : 3 ≤ i
  · exact base_step q i h
  have step (k : ℕ) : model q 0 (k+1) =
      numer q 0 (k+1) + ∑ j ∈ range (k+1), lag q 0 j * model q 0 (k-j) :=
    residual _ _ (by rfl) k
  obtain ⟨e0,e1,e2,e3,e4,_⟩ := base_lags q
  rw [step (i+2)]
  interval_cases i <;> norm_num [numer,sum_range_succ,e0,e1,e2,e3,e4] <;> ring

lemma a_step (n k : ℕ) :
    A n (k+4) = (1+t)*A n (k+3) - t*A n (k+1) - u*Q n*A n (k+3) := by
  unfold A Q
  rw [early_base _ (k+1) (by omega)]
  push_cast
  rw [show 1+t=2*u by linarith [te],t]
  ring

lemma a_init (n : ℕ) :
    A n 1 = (1-Q n)*u ∧ A n 2 = (1-3*Q n+Q n^2)*u^2 ∧
    A n 3 = (2-7*Q n+5*Q n^2-Q n^3)*u^3 := by
  have e (q : ℚ) : model q 0 1 = 1-q ∧ model q 0 2 = 1-3*q+q^2 ∧
      model q 0 3 = 2-7*q+5*q^2-q^3 := by
    have f (k : ℕ) : model q 0 (k+1) =
        ∑ i ∈ range (k+1), raw q 0 i * model q 0 (k-i) := gen_step _ k
    have z : model q 0 0 = 1 := gen_zero _
    have a : model q 0 1 = 1-q := by rw [f 0];norm_num [z,raw,dval,digit]
    have b : model q 0 2 = 1-3*q+q^2 := by
      rw [f 1];norm_num [sum_range_succ,a,z,raw,dval,digit];ring
    refine ⟨a,b,?_⟩
    rw [f 2];norm_num [sum_range_succ,b,a,z,raw,dval,digit];ring
  obtain ⟨a,b,d⟩ := e (qn n)
  simp only [A,a,b,d,Q,pow_one];push_cast;exact ⟨rfl,rfl,rfl⟩

def diffA (n k : ℕ) := A n (k+2) - A n (k+1)
def Y (n k : ℕ) := (A n (k+3) - t*(A n (k+2)+A n (k+1))) / D
def x (n : ℕ) := Real.exp (-(rate * Q n))

lemma xp (n : ℕ) : 0 < x n := Real.exp_pos _
lemma xl (n : ℕ) : x n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos rp (qp n)).le)

lemma drift {n : ℕ} (hn : 11 ≤ n) (k : ℕ) (hk : k+2 ≤ n) :
    |diffA n k| ≤ 4*(3/4:ℝ)^k + 2*Q n := by
  have hq := qp n
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 2
    · have h1 := abs_le.mp (a_bound hn (by omega : k+1 ≤ n))
      have h2 := abs_le.mp (a_bound hn hk)
      rw [diffA,abs_le]
      have : 2 ≤ 4*(3/4:ℝ)^k := by interval_cases k <;> norm_num
      constructor <;> linarith
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by omega)
    have h0 := ih i (by omega) (by omega)
    have h1 := ih (i+1) (by omega) (by omega)
    have he : diffA n (i+2) = t * (diffA n i + diffA n (i+1)) -
        u*Q n*A n (i+3) := by
      unfold diffA;rw [a_step];ring
    rw [he]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul (u*Q n),abs_of_pos tp,abs_of_pos (mul_pos up hq)]
    have ha := mul_le_mul tl ((abs_add_le _ _).trans (add_le_add h0 h1)) (abs_nonneg _) (by norm_num)
    have hb := mul_le_of_le_one_right (mul_pos up hq).le (a_bound hn (by omega : i+3 ≤ n))
    apply (add_le_add ha (hb.trans (mul_le_of_le_one_left hq.le ul))).trans
    rw [pow_add _ i 2,pow_succ _ i]
    linarith [pow_pos (by norm_num : (0:ℝ)<3/4) i]

lemma y_step (n k : ℕ) : Y n (k+1) = Y n k - rate * Q n * A n (k+3) := by
  unfold Y
  apply mul_left_cancel₀ dp.ne'
  rw [mul_sub,mul_div_cancel₀ _ dp.ne',mul_div_cancel₀ _ dp.ne',a_step]
  linear_combination (Q n * A n (k+3))*rt

lemma y_near {n : ℕ} (hn : 11 ≤ n) (k : ℕ) (hk : k+3 ≤ n) :
    |Y n k - A n (k+3)| ≤ 6*(3/4:ℝ)^k + 3*Q n := by
  have h : D * (Y n k - A n (k+3)) = t * (diffA n k + 2*diffA n (k+1)) := by
    rw [mul_sub,Y,mul_div_cancel₀ _ dp.ne',D,diffA,diffA];ring
  have hl := congrArg abs h
  rw [abs_mul,abs_mul t,abs_of_pos dp,abs_of_pos tp] at hl
  have ha := abs_add_le (diffA n k) (2*diffA n (k+1))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha
  have h0 := drift hn k (by omega)
  have h1 := drift hn (k+1) hk
  have hb := mul_le_mul tl ha (abs_nonneg _) (by norm_num)
  have hc := mul_le_mul_of_nonneg_right dl (abs_nonneg (Y n k - A n (k+3)))
  rw [pow_succ] at h1
  linarith [pow_pos (by norm_num : (0:ℝ)<3/4) k]

lemma y_init {n : ℕ} (hn : 11 ≤ n) : |Y n 0 - c| ≤ 24*Q n := by
  obtain ⟨b1,b2,b3⟩ := a_init n
  have hq := qp n
  have hu := ql hn
  have hq2 : Q n ^ 2 ≤ Q n := by nlinarith
  have hq3 : Q n ^ 3 ≤ Q n := by nlinarith [mul_le_mul_of_nonneg_right hq2 hq.le]
  have h : D*(Y n 0-c) = t * ((-7*Q n+5*Q n^2-Q n^3) +
      (3*Q n-Q n^2)*u^2 + Q n*u) := by
    rw [mul_sub,Y,mul_div_cancel₀ _ dp.ne',ct,Nat.zero_add,Nat.zero_add,Nat.zero_add,b1,b2,b3]
    rw [← show t = u^3 from rfl,u2];ring
  have hz := congrArg abs h
  rw [abs_mul,abs_mul t,abs_of_pos dp,abs_of_pos tp] at hz
  have hab : |(-7*Q n+5*Q n^2-Q n^3) + (3*Q n-Q n^2)*u^2 + Q n*u| ≤ 12*Q n := by
    rw [abs_le]
    have h0 : 0 ≤ 3*Q n-Q n^2 := by linarith
    have h1 := mul_nonneg h0 (sq_nonneg u)
    have h2 := mul_le_of_le_one_right h0 (show u^2 ≤ 1 by linarith [u2,up])
    have h3 := mul_le_of_le_one_right hq.le ul
    constructor <;> linarith [mul_pos hq up,pow_pos hq 3,sq_nonneg (Q n)]
  have hl := mul_le_mul tl hab (abs_nonneg _) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right dl (abs_nonneg (Y n 0-c))]

lemma x_err {n : ℕ} (hn : 11 ≤ n) : |1 - rate*Q n - x n| ≤ 4*Q n^2 := by
  have h := mul_pos rp (qp n)
  have hl := mul_le_mul_of_nonneg_right rl (qp n).le
  have e := Real.abs_exp_sub_one_sub_id_le (x:= -(rate*Q n)) (by
    rw [abs_neg,abs_of_pos h];linarith [ql hn])
  rw [abs_sub_comm,sub_sub_eq_add_sub]
  unfold x
  rw [show Real.exp (-(rate*Q n)) + rate*Q n - 1 =
      Real.exp (-(rate*Q n)) - 1 - -(rate*Q n) by ring]
  exact e.trans (by nlinarith [sq_le_sq' (by linarith : -(2*Q n) ≤ rate*Q n) hl])

lemma tracking {n : ℕ} (hn : 11 ≤ n) (k : ℕ) (hk : k+3 ≤ n) :
    |Y n k - c*x n^k| ≤ (24+48*(1-(3/4:ℝ)^k))*Q n + 10*k*Q n^2 := by
  have hq := qp n
  induction k with
  | zero => simpa using y_init hn
  | succ k ih =>
    have hz : 0 ≤ 1-rate*Q n := by nlinarith [rl,ql hn]
    have hu := sub_le_self (1:ℝ) (mul_pos rp hq).le
    have hx := mul_le_one₀ cl (pow_pos (xp n) k).le (pow_le_one₀ (xp n).le (xl n))
    have he : Y n (k+1)-c*x n^(k+1) =
        (1-rate*Q n)*(Y n k-c*x n^k) + rate*Q n*(Y n k-A n (k+3)) +
         (1-rate*Q n-x n)*(c*x n^k) := by rw [y_step,pow_succ];ring
    rw [he]
    have h1 := abs_add_le ((1-rate*Q n)*(Y n k-c*x n^k)) (rate*Q n*(Y n k-A n (k+3)))
    rw [abs_mul,abs_mul (rate*Q n),abs_of_nonneg hz,abs_of_pos (mul_pos rp hq)] at h1
    have h2 := (mul_le_of_le_one_left (abs_nonneg (Y n k-c*x n^k)) hu).trans (ih (by omega))
    have h3 := mul_le_mul (mul_le_mul_of_nonneg_right rl hq.le) (y_near hn k (by omega))
      (abs_nonneg _) (by positivity)
    apply (abs_add_le _ _).trans
    apply (add_le_add (h1.trans (add_le_add h2 h3)) (show
        |(1-rate*Q n-x n)*(c*x n^k)| ≤ 4*Q n^2 by
      rw [abs_mul,abs_of_pos (mul_pos cp (pow_pos (xp n) k))]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans (x_err hn))).trans
    push_cast;rw [pow_succ];apply le_of_eq;ring

lemma decay {n k : ℕ} (he : n = k+3) : (3/4:ℝ)^k ≤ 4*Q n := by
  subst n
  rw [qu,show (3/4:ℝ) = (1+1/3:ℝ)⁻¹ by norm_num,inv_pow]
  push_cast
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/3) k
  rw [inv_eq_one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

lemma last_power {n k : ℕ} (hn : 11 ≤ n) (he : n = k+3) :
    |x n^k-Real.exp (-rate)| ≤ 16*Q n := by
  have hq := qp n
  have h1 := ql hn
  have h2 := mul_le_mul_of_nonneg_right rl hq.le
  have h3 := mul_pos rp hq
  have hk : (k:ℝ)*Q n = 1-4*Q n := by
    have e : (n:ℝ) = k+3 := by exact_mod_cast he
    have eq := qs n
    rw [e] at eq
    linarith
  have e : (k:ℝ) * -(rate * Q n) = -rate + 4*rate*Q n := by
    linear_combination -rate * hk
  rw [x,← Real.exp_nat_mul,e,Real.exp_add,← mul_sub_one,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr rp.le))).trans
  have h : |4*rate*Q n| ≤ 1 := by rw [abs_of_pos (by linarith : 0 < 4*rate*Q n)];linarith
  apply (Real.abs_exp_sub_one_le h).trans
  rw [abs_of_pos (by linarith : 0 < 4*rate*Q n)];linarith

def mainConstant := Real.exp (-rate) / Real.sqrt 5

lemma main_pos : 0 < mainConstant := div_pos (Real.exp_pos _) (by positivity)

lemma at_end {n : ℕ} (hn : 11 ≤ n) : |A n n - mainConstant| ≤ 125*Q n := by
  let k := n-3
  have he : n = k+3 := by unfold k;omega
  have hq := qp n
  have h1 := y_near hn k he.ge
  have h2 := tracking hn k he.ge
  have h3 : |c*x n^k-mainConstant| ≤ 16*Q n := by
    rw [show mainConstant = c*Real.exp (-rate) by unfold mainConstant c;ring,
      ← mul_sub,abs_mul,abs_of_pos cp]
    exact (mul_le_of_le_one_left (abs_nonneg _) cl).trans (last_power hn he)
  have h4 : (k:ℝ)*Q n ≤ 1 := by
    have h : (k:ℝ) ≤ n := by exact_mod_cast (show k≤n by omega)
    linarith [qs n,mul_le_mul_of_nonneg_right h hq.le]
  have h5 := mul_le_mul_of_nonneg_right h4 hq.le
  have h6 := mul_nonneg (pow_pos (by norm_num : (0:ℝ)<3/4) k).le hq.le
  rw [← he,abs_sub_comm] at h1
  linarith [decay he,abs_sub_le (A n n) (Y n k) mainConstant,
    abs_sub_le (Y n k) (c*x n^k) mainConstant]

lemma top_scale {n : ℕ} (hn : 11 ≤ n) :
    (solution n:ℝ) / (((n:ℝ)+1)*φ)^n = A n n := by
  have he := target_value n
  rw [winner_zero hn,Nat.sub_zero,coefficient_formula hn,target_model hn] at he
  rw [A,he,u,qn]
  push_cast;rw [mul_pow,inv_pow,div_pow (1:ℝ),one_pow];ring

/-- An explicit O(1/n) error for the normalized maximum. -/
theorem maximum_error {n : ℕ} (hn : 11 ≤ n) :
    |(solution n:ℝ) / (((n:ℝ)+1)*φ)^n - Real.exp (-rate)/Real.sqrt 5| ≤
      125/((n:ℝ)+1) := by
  rw [top_scale hn,show 125 / ((n:ℝ)+1) = 125*Q n by rw [qu];ring]
  exact at_end hn

lemma gap_scale {n : ℕ} (hn : 11 ≤ n) :
    ((solution n:ℝ) - (secondValue n:ℝ)) / ((n:ℝ)+1)^(n-1) =
      2-8*Q n+3*Q n^2 := by
  rw [second_identity hn,alpha]
  unfold Q
  push_cast
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ (by positivity)]

def rel (n : ℕ) := ((solution n:ℝ) - secondValue n) / solution n
def scale (n : ℕ) := ((n:ℝ)+1)*φ^n
def gapConstant : ℝ := 2*Real.sqrt 5 * Real.exp rate

lemma limit_Q : Tendsto Q atTop (𝓝 0) := by
  simpa only [show Q = (fun n : ℕ => 1 / ((n:ℝ)+1)) from funext qu] using
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma bound_limit {f : ℕ → ℝ} {a K : ℝ}
    (h : ∀ᶠ n in atTop, |f n - a| ≤ K*Q n) : Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h
    (by simpa using limit_Q.const_mul K)

theorem maximum_asymptotic :
    Tendsto (fun n : ℕ => (solution n:ℝ) / (((n:ℝ)+1)*φ)^n) atTop (𝓝 mainConstant) := by
  apply bound_limit (K:=125)
  filter_upwards [eventually_ge_atTop 11] with n hn
  rw [top_scale hn];exact at_end hn

lemma gap_error {n : ℕ} (hn : 11 ≤ n) :
    |((solution n:ℝ) - secondValue n) / ((n:ℝ)+1)^(n-1) - 2| ≤ 8*Q n := by
  rw [gap_scale hn,abs_le]
  constructor <;> nlinarith [qp n,ql hn]

theorem absolute_asymptotic :
    Tendsto (fun n : ℕ => ((solution n:ℝ) - secondValue n) / ((n:ℝ)+1)^(n-1))
      atTop (𝓝 2) := by
  apply bound_limit (K:=8)
  exact (eventually_ge_atTop 11).mono (fun _ h => gap_error h)

lemma rel_eq {n : ℕ} (hn : 11 ≤ n) :
    scale n * rel n = (((solution n:ℝ) - secondValue n) / ((n:ℝ)+1)^(n-1)) / A n n := by
  rw [← top_scale hn,scale,rel,div_div_eq_mul_div,mul_pow]
  have e : ((n:ℝ)+1)^n = ((n:ℝ)+1)^(n-1)*((n:ℝ)+1) := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [e]
  by_cases h : (solution n : ℝ) = 0
  · simp [h]
  field_simp
  ring

lemma gc_eq : gapConstant = 2/mainConstant := by
  rw [gapConstant,mainConstant,Real.exp_neg,div_div_eq_mul_div]
  simp [div_eq_mul_inv]

/-- Relative error in the scaled gap is O(1/(n+1)), with an explicit coefficient. -/
theorem relative_error {n : ℕ} (hn : 11 ≤ n) (hs : 250*Q n ≤ mainConstant) :
    |scale n * rel n - gapConstant| ≤
      ((8*mainConstant+250)/(mainConstant/2*mainConstant)) * Q n := by
  have hq := qp n
  have hp := main_pos
  have ht := at_end hn
  have h1 : mainConstant/2 ≤ A n n := by linarith [(abs_le.mp ht).1]
  have h2 : 0 < A n n := by linarith
  let g := ((solution n:ℝ) - secondValue n) / ((n:ℝ)+1)^(n-1)
  have h3 : |g-2| ≤ 8*Q n := gap_error hn
  rw [rel_eq hn,gc_eq,div_sub_div _ _ h2.ne' hp.ne',abs_div,
    abs_of_pos (mul_pos h2 hp),div_mul_eq_mul_div _ _ (Q n),mul_comm (A n n) 2]
  apply div_le_div₀ (by positivity) _ (by positivity) (mul_le_mul_of_nonneg_right h1 hp.le)
  change |g*mainConstant - 2*A n n| ≤ _
  rw [show g*mainConstant - 2*A n n = (g-2)*mainConstant - 2*(A n n-mainConstant) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (2:ℝ),abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_right h3 hp.le]

theorem relative_asymptotic :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*φ^n *
      (((solution n:ℝ)-secondValue n) / solution n)) atTop
      (𝓝 (2*Real.sqrt 5 * Real.exp (φ^2 / Real.sqrt 5))) := by
  have h : Tendsto (fun n => 250*Q n) atTop (𝓝 0) := by simpa using limit_Q.const_mul 250
  apply bound_limit (K:=(8*mainConstant+250)/(mainConstant/2*mainConstant))
  filter_upwards [eventually_ge_atTop 11,h.eventually_lt_const main_pos] with n hn hs
  exact relative_error hn hs.le

theorem ratio_to_one :
    Tendsto (fun n : ℕ => (secondValue n:ℝ) / solution n) atTop (𝓝 1) := by
  have h : Tendsto scale atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt one_lt_gold)
    intro n
    exact le_mul_of_one_le_left (pow_pos gold_pos n).le (by simp)
  have hr : Tendsto (fun n => scale n * rel n) atTop (𝓝 gapConstant) := relative_asymptotic
  have hv : Tendsto rel atTop (𝓝 0) := (hr.div_atTop h).congr' (Eventually.of_forall fun n =>
    mul_div_cancel_left₀ _ (mul_pos (by positivity) (pow_pos gold_pos n)).ne')
  have hpos := maximum_asymptotic.eventually_const_lt main_pos
  have hlim : Tendsto (fun n => 1 - rel n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hv
  apply hlim.congr'
  filter_upwards [hpos] with n hn
  have he : (solution n:ℝ) ≠ 0 := by intro e;rw [e,zero_div] at hn;exact (lt_irrefl _ hn)
  rw [rel,sub_div,div_self he,sub_sub_cancel]

def B (n : ℕ) := model (qn n) 0
def J (n : ℕ) := squareCoeff (qn n)

lemma bzero (n : ℕ) : B n 0 = 1 := gen_zero _

lemma b_nonneg {n : ℕ} (hn : 80 ≤ n) (k : ℕ) : 0 ≤ B n k := by
  have h : ∀ j, j < k → Classes.entry (qn n) 4 j ≤ raw (qn n) 0 j := by
    intro i _
    simp [Classes.entry,Classes.adjust,(qnpos n).le]
  exact Classes.lift_nn h (Classes.l_nn (qnpos n) (Classes.q80 hn) k) k le_rfl

lemma b_inc {n : ℕ} (hn : 80 ≤ n) {k : ℕ} (hk : 1 ≤ k) : B n k ≤ B n (k+2) := by
  have v := Cert.valid_at (qnpos n) (q_large (by omega : 60 ≤ n))
  have e : 1/3 < cg (qn n) 0 k := by
    by_cases h : k < 4
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact v.early 0 (by decide) i (by omega)
    exact (cone (by norm_num) (by norm_num) (v.factors 0 (by decide)) (v.cgSeed 0 (by decide))
      (fun i _ => (cg_rec _ (by decide : 0 ≤ 2) i).ge) k (by omega)).1
  simp only [cg,dval,Nat.cast_zero,zero_mul,sub_zero,one_pow,one_mul] at e
  unfold B;linarith

lemma b_eight {n : ℕ} (hn : 80 ≤ n) (k : ℕ) : B n k ≤ B n (k+8) := by
  by_cases h : k = 0
  · subst k
    have e := (cg_lower (qnpos n) (q_large (by omega : 60 ≤ n)) (show 6 ≤ 6 by decide)).1
    simp only [cg,dval,Nat.cast_zero,zero_mul,sub_zero,one_pow,one_mul] at e
    change 61/10 < B n 8 - B n 6 at e
    rw [bzero,Nat.zero_add]
    linarith [b_nonneg hn 6]
  exact (b_inc hn (by omega : 1 ≤ k)).trans ((b_inc hn (by omega : 1 ≤ k+2)).trans
    ((b_inc hn (by omega : 1 ≤ k+4)).trans (b_inc hn (by omega : 1 ≤ k+6))))

lemma b_scale {n : ℕ} (hn : 80 ≤ n) (k : ℕ) (hk : 8 ≤ k) (d : ℕ) :
    (3/2:ℚ)^d * B n k ≤ B n (k+d) := by
  have hu := q_large (by omega : 60 ≤ n)
  induction d with
  | zero => simp
  | succ d ih =>
    have h : fast * B n (k+d) < B n (k+d+1) :=
      model_fast hu (Cert.valid_at (qnpos n) hu) _ (by omega)
    rw [pow_succ',mul_assoc]
    apply (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℚ)≤3/2)).trans
    exact (mul_le_mul_of_nonneg_right (show 3/2 ≤ fast by norm_num [fast])
      (b_nonneg hn _)).trans h.le

lemma b_shift {n : ℕ} (hn : 80 ≤ n) {k i d : ℕ} (hi : i+8+d ≤ k) :
    (3/2:ℚ)^d * B n i ≤ B n k := by
  have h := b_scale hn (i+8) (by omega) (k-(i+8))
  rw [Nat.add_sub_of_le (by omega : i+8 ≤ k)] at h
  exact (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (b_eight hn i)
    (b_nonneg hn i) (by positivity)).trans h

lemma j_eq (n k : ℕ) : J n k = ∑ i ∈ range (k+1), B n i * B n (k-i) := rfl

lemma j_nonneg {n : ℕ} (hn : 80 ≤ n) (k : ℕ) : 0 ≤ J n k := by
  rw [j_eq]
  exact sum_nonneg (fun _ _ => mul_nonneg (b_nonneg hn _) (b_nonneg hn _))

lemma j_pos {n : ℕ} (hn : 80 ≤ n) {k : ℕ} (hk : 8 ≤ k) : 0 < J n k := by
  rw [j_eq]
  apply sum_pos' (fun _ _ => mul_nonneg (b_nonneg hn _) (b_nonneg hn _))
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  have h := b_shift hn (show 0+8+0 ≤ k by omega)
  rw [bzero,pow_zero,one_mul] at h
  rw [Nat.sub_zero,bzero,one_mul]
  exact zero_lt_one.trans_le h

lemma right_shift {n : ℕ} (hn : 80 ≤ n) {k m : ℕ} (h : k ≤ m) :
    (∑ i ∈ range (k+1), B n i * B n (m-i)) ≤ J n m := by
  rw [j_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun _ _ _ => mul_nonneg (b_nonneg hn _) (b_nonneg hn _))

lemma j_shift {n : ℕ} (hn : 80 ≤ n) {m k d : ℕ} (h : k+8+d ≤ m) :
    (3/2:ℚ)^d * J n k ≤ J n m := by
  rw [j_eq,mul_sum]
  apply le_trans _ (right_shift hn (by omega : k ≤ m))
  refine sum_le_sum fun i hi => ?_
  have := mem_range.mp hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b_shift hn (by omega)) (b_nonneg hn _)

/-- Shift either factor of each summand by two. At least one has index ≥ 8. -/
lemma j_growth {n : ℕ} (hn : 80 ≤ n) {k : ℕ} (hk : 16 ≤ k) :
    9*J n k ≤ 8*J n (k+2) := by
  let f (i : ℕ) := B n i * B n (k+2-i)
  have h : (9/4:ℚ)*J n k ≤ ∑ i ∈ range (k+1), (f i + f (k-i)) := by
    rw [j_eq,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    unfold f
    rw [show k+2-i = k-i+2 by omega,show k+2-(k-i) = i+2 by omega]
    by_cases h : 8 ≤ i
    · apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (b_nonneg hn _) (b_nonneg hn _)))
      have ht := mul_le_mul_of_nonneg_left (b_scale hn i h 2) (b_nonneg hn (k-i))
      linarith
    · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (b_nonneg hn _) (b_nonneg hn _)))
      have ht := mul_le_mul_of_nonneg_left (b_scale hn (k-i) (by omega) 2) (b_nonneg hn i)
      linarith
  rw [sum_add_distrib] at h
  have eq : (∑ i ∈ range (k+1), f (k-i)) = ∑ i ∈ range (k+1), f i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect f (k+1)
  rw [eq] at h
  have ht : (∑ i ∈ range (k+1), f i) ≤ J n (k+2) := right_shift hn (by omega)
  linarith

/-- Values whose entire upper interval, including themselves, is attained
uniquely. The row is compared only on its n meaningful coordinates. -/
def strictValues (n : ℕ) : Set ℚ :=
  {v | (∃ b a, Legal n b a ∧ value n b a = v) ∧
    ∀ b a b' a', Legal n b a → Legal n b' a' → v ≤ value n b a →
      value n b a = value n b' a' → b = b' ∧ ∀ i, i < n → a i = a' i}

def Lcount (n : ℕ) := (strictValues n).ncard

lemma strict_finite (n : ℕ) : (strictValues n).Finite := by
  let f (r : Fin (n+2) × (Fin n → Fin (n+2))) :=
    value n r.1.val (fun i => if h : i < n then (r.2 ⟨i,h⟩).val else 0)
  apply (Set.finite_range f).subset
  rintro v ⟨⟨b,a,ha,rfl⟩,_⟩
  let g (i : Fin n) : Fin (n+2) := ⟨a i.val, Nat.lt_succ_of_le (ha.upper _ i.isLt)⟩
  refine ⟨(⟨b,Nat.lt_succ_of_le ha.bmax⟩,g),?_⟩
  unfold f value det
  congr 1
  ext i j
  simp only [ht,Matrix.of_apply,dif_pos (show j.val-i.val < n by omega),g]

lemma small_tail {n m k d : ℕ} (hn : 80 ≤ n) (h : m+8+d ≤ k) (p : Moves m) :
    (3/2:ℚ)^d * tailLoss (qn n) p ≤ (m:ℚ)^2 * J n k := by
  rw [tailLoss,mul_sum]
  have eq : (m:ℚ)^2 * J n k = ∑ _i : Fin m, (m:ℚ)*J n k := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
  rw [eq]
  refine sum_le_sum fun i _ => ?_
  have he : |(offset i.val:ℚ)-offset (p i).val| ≤ m := by
    rw [← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact Nat.cast_le.mpr (Stable.offset_bound i (p i)).le
  have hb := (le_abs_self (((offset i.val : ℚ)-offset (p i).val)*(-1:ℚ)^i.val))
  rw [abs_mul,abs_neg_one_pow,mul_one] at hb
  rw [mul_left_comm]
  exact mul_le_mul (hb.trans he) (j_shift hn (by omega : i.val+8+d ≤ k))
    (mul_nonneg (by positivity) (j_nonneg hn _)) (by positivity)

lemma inside {n m k d : ℕ} (hn : 80 ≤ n) (hk : 18 ≤ k) (hk' : 2*k < n)
    (h : m+8+d ≤ k) (hb : 9*(m:ℚ)^2 < (3/2:ℚ)^d) (p : Moves m) :
    loss n (n+1) (moved n p) < J n k - J n (k-2) := by
  rw [tail_formula (by omega) (by omega)]
  have hg := j_growth hn (show 16 ≤ k-2 by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ k)] at hg
  have hp := j_pos hn (by omega : 8 ≤ k)
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℚ) ≤ (3/2:ℚ)^d)
  have he := mul_lt_mul_of_pos_right hb hp
  have hx := mul_le_mul_of_nonneg_left hg (by positivity : (0:ℚ) ≤ (3/2:ℚ)^d)
  linarith [small_tail hn h p]

lemma loss_anti {n b b' : ℕ} {a a' : ℕ → ℕ} (h : value n b a ≤ value n b' a') :
    loss n b' a' ≤ loss n b a :=
  div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left h (pow_pos (qnpos n) n).le) _) (qnpos n).le

def Clear (n k : ℕ) := k*(k-1) < n+1 ∨ Nat.Prime (n+1)

lemma above_cut {n b k : ℕ} {a : ℕ → ℕ} (hn : 80 ≤ n) (hk : 18 ≤ k) (hk' : 2*k < n)
    (hc : Clear n k) (ha : Legal n b a) (hit : loss n b a < J n k - J n (k-2)) :
    value n b a ∈ strictValues n := by
  have witness (d : ℕ) (r : ℕ → ℕ) (hr : Legal n d r) (he : value n b a ≤ value n d r) :
      ∃ p : Moves k, Matches n d r (moved n p) := by
    obtain ⟨rfl,e⟩ := Classes.sharp_window (by omega) (by omega : 2 ≤ k)
      hk' hr ((loss_anti he).trans_lt hit)
    exact realize (by omega) (by omega) hr e
  refine ⟨⟨b,a,ha,rfl⟩,?_⟩
  intro d r d' r' hr hr' he eq
  obtain ⟨p,hp⟩ := witness _ _ hr he
  obtain ⟨p',hp'⟩ := witness _ _ hr' (he.trans_eq eq)
  have id := Stable.no_ties (by omega : 11 ≤ n) (by omega : 2*k ≤ n+1) hc
    (show value n (n+1) (moved n p) = value n (n+1) (moved n p') by
      rw [← matches_value hp,← matches_value hp',eq])
  subst p'
  exact ⟨hp.1.trans hp'.1.symm,fun i hi => (hp.2 i hi).trans (hp'.2 i hi).symm⟩

theorem factorial_bound {n m k d : ℕ} (hn : 80 ≤ n) (hk : 18 ≤ k) (hk' : 2*k < n)
    (hc : Clear n k) (h : m+8+d ≤ k) (hb : 9*(m:ℚ)^2 < (3/2:ℚ)^d) :
    m.factorial ≤ Lcount n := by
  have hc' : Clear n m :=
    hc.imp_left (fun e => lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) e)
  have hi := Stable.no_ties (by omega : 11 ≤ n) (by omega : 2*m ≤ n+1) hc'
  have e := Set.ncard_le_ncard_of_injOn
    (s:=Set.univ) (fun p : Moves m => value n (n+1) (moved n p))
    (fun p _ => above_cut hn hk hk' hc (legal_moved (by omega) (by omega) p)
      (inside hn hk hk' h hb p)) hi.injOn (strict_finite n)
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,Moves,Fintype.card_perm,Fintype.card_fin,
    Lcount] using e

def root (n : ℕ) := Real.sqrt (n:ℝ)
def widthN (n : ℕ) := ⌊root n⌋₊
def halfN (n : ℕ) := ⌊(n:ℝ)/2 - 1⌋₊
def inner (k : ℕ) := k - (widthN k + 8)

lemma cast_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

lemma root_top : Tendsto root atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [cast_top.eventually_ge_atTop (max b 0 ^ 2)] with n hn
  exact le_trans (le_max_left _ _) ((Real.le_sqrt (le_max_right _ _) (Nat.cast_nonneg n)).mpr hn)

lemma width_top : Tendsto widthN atTop atTop := tendsto_nat_floor_atTop.comp root_top

lemma half_top : Tendsto halfN atTop atTop := by
  have h := tendsto_atTop_add_const_right atTop (-1:ℝ) (cast_top.atTop_div_const (by norm_num : (0:ℝ)<2))
  exact tendsto_nat_floor_atTop.comp h

lemma width_sq (n : ℕ) : widthN n * widthN n ≤ n := by
  have h : (↑(widthN n):ℝ) ≤ Real.sqrt (n:ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
  have e := (Real.le_sqrt (by positivity) (by positivity)).mp h
  rw [sq] at e;exact_mod_cast e

lemma fit {k : ℕ} (hk : 18 ≤ k) : widthN k + 8 ≤ k := by
  have h := width_sq k
  by_cases e : 8 ≤ widthN k
  · nlinarith
  · omega

lemma domination : ∀ᶠ k in atTop, 9*(↑(inner k):ℚ)^2 < (3/2:ℚ)^(widthN k) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have he := (h.comp width_top).eventually_lt_const (by norm_num : (0:ℝ)<1/144)
  filter_upwards [he,width_top.eventually_ge_atTop 1] with k hk h1
  let d := widthN k
  change (d:ℝ)^4 * (2/3:ℝ)^d < 1/144 at hk
  rw [show (2/3:ℝ)=(3/2:ℝ)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,
      div_lt_iff₀ (by positivity)] at hk
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h1
  have h2 : (k:ℝ) ≤ 4*(d:ℝ)^2 := by
    have hv : Real.sqrt (k:ℝ) < (d:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [Real.sq_sqrt (by positivity : (0:ℝ) ≤ k), Real.sqrt_nonneg (k:ℝ)]
  have h3 : (inner k:ℝ) ≤ 4*(d:ℝ)^2 :=
    (Nat.cast_le.mpr (Nat.sub_le k (widthN k + 8))).trans h2
  have h4 : 9*(inner k:ℝ)^2 < (3/2:ℝ)^d := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  apply (Rat.cast_lt (K:=ℝ)).mp
  push_cast
  exact h4

theorem factorial_eventually :
    ∀ᶠ k in atTop, ∀ n : ℕ, 80 ≤ n → 2*k < n → Clear n k →
      (inner k).factorial ≤ Lcount n := by
  filter_upwards [domination,eventually_ge_atTop 18] with k he hk
  intro n hn h hc
  exact factorial_bound hn hk h hc (by unfold inner;have := fit hk;omega) he

lemma general_count :
    ∀ᶠ n in atTop, (inner (widthN n)).factorial ≤ Lcount n := by
  filter_upwards [width_top.eventually factorial_eventually,eventually_ge_atTop 80,
    width_top.eventually_ge_atTop 3] with n he hn hw
  have h := width_sq n
  apply he n hn (by nlinarith)
  exact Or.inl (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans h))

lemma prime_count :
    ∀ᶠ n in atTop, Nat.Prime (n+1) → (inner (halfN n)).factorial ≤ Lcount n := by
  filter_upwards [half_top.eventually factorial_eventually,eventually_ge_atTop 80] with n he hn
  intro h
  have h80 : (80:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (halfN n:ℝ) ≤ (n:ℝ)/2-1 := Nat.floor_le (by linarith)
  exact he n hn (by exact_mod_cast (show 2*(halfN n:ℝ) < n by linarith)) (Or.inr h)

lemma width_ratio : Tendsto (fun n => (widthN n:ℝ)/root n) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp root_top

lemma half_ratio : Tendsto (fun n : ℕ => (halfN n:ℝ)/n) atTop (𝓝 (1/2)) := by
  have h := tendsto_atTop_add_const_right atTop (-1:ℝ) (cast_top.atTop_div_const (by norm_num : (0:ℝ)<2))
  have h0 : Tendsto (fun n => (halfN n:ℝ)/((n:ℝ)/2-1)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp h
  have h1 := (cast_top.const_div_atTop 1).const_sub (1/2)
  have h2 := h0.mul h1
  rw [sub_zero,one_mul] at h2
  apply h2.congr'
  filter_upwards [cast_top.eventually_ge_atTop 4] with n hn
  have hne : (n:ℝ)/2-1 ≠ 0 := by linarith
  have hp : (n:ℝ) ≠ 0 := by linarith
  rw [show (1:ℝ)/2-1/n = ((n:ℝ)/2-1)/n by field_simp,
    ← mul_div_assoc,div_mul_cancel₀ _ hne]

lemma inner_ratio : Tendsto (fun k : ℕ => (inner k:ℝ)/k) atTop (𝓝 1) := by
  have h0 := width_ratio.mul (root_top.const_div_atTop 1)
  have h1 := (h0.add (cast_top.const_div_atTop 8)).const_sub 1
  rw [mul_zero,zero_add,sub_zero] at h1
  apply h1.congr'
  filter_upwards [eventually_ge_atTop 18] with k hk
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr : 0 < root k := Real.sqrt_pos.mpr hp
  rw [inner,Nat.cast_sub (fit hk),Nat.cast_add,Nat.cast_ofNat]
  have hs : root k ^ 2 = k := Real.sq_sqrt hp.le
  rw [← mul_div_mul_comm,← sq,hs];field_simp

lemma inner_mul {w : ℕ → ℕ} {z : ℕ → ℝ} {a : ℝ} (hw : Tendsto w atTop atTop)
    (h : Tendsto (fun n => (w n:ℝ)/z n) atTop (𝓝 a)) :
    Tendsto (fun n => (inner (w n):ℝ)/z n) atTop (𝓝 a) := by
  have ht : Tendsto (fun n => (inner (w n):ℝ)/(w n:ℝ) * ((w n:ℝ)/z n))
      atTop (𝓝 (1*a)) := (inner_ratio.comp hw).mul h
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [hw.eventually_ge_atTop 1] with n hn
  have ne : (w n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_div_assoc,div_mul_cancel₀ _ ne]

lemma log_factorial_lower {k : ℕ} (hk : 0 < k) :
    (k:ℝ)*(Real.log k-1) ≤ Real.log k.factorial := by
  have hp : 0 < (k:ℝ) := by positivity
  have hf : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h := Real.log_le_log (div_pos (pow_pos hp k) hf) (Real.pow_div_factorial_le_exp _ hp.le k)
  rw [Real.log_div (pow_pos hp _).ne' hf.ne',Real.log_pow,Real.log_exp] at h
  linarith

lemma rank_limit {z : ℕ → ℝ} {w : ℕ → ℕ} {a b : ℝ} (ha : 0 < a)
    (hz : Tendsto z atTop atTop) (hw : Tendsto (fun n => (w n:ℝ)/z n) atTop (𝓝 a))
    (he : ∀ᶠ n : ℕ in atTop, Real.log (z n) = b*Real.log n) :
    Tendsto (fun n => (w n:ℝ)/z n * ((Real.log (w n)-1)/Real.log n)) atTop (𝓝 (a*b)) := by
  apply hw.mul
  have ht := ((hw.log ha.ne').sub_const 1).div_atTop (Real.tendsto_log_atTop.comp cast_top)
  have hs := ht.add_const b
  rw [zero_add] at hs
  apply hs.congr'
  filter_upwards [hw.eventually_const_lt ha,he,hz.eventually (eventually_gt_atTop 0),
    cast_top.eventually (eventually_gt_atTop 1)] with n h e h0 h1
  have hw0 := (div_pos_iff_of_pos_right h0).mp h
  have hl := Real.log_pos h1
  change (Real.log ((w n:ℝ)/z n)-1)/Real.log n + b = _
  rw [Real.log_div hw0.ne' h0.ne',e]
  field_simp
  ring

def quotient (z : ℕ → ℝ) (n : ℕ) : EReal :=
  ↑(Real.log (Lcount n) / (z n * Real.log n))

lemma rank_liminf {z : ℕ → ℝ} {w : ℕ → ℕ} {a b : ℝ} {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (ha : 0 < a)
    (hz : Tendsto z atTop atTop) (hw : Tendsto (fun n => (w n:ℝ)/z n) atTop (𝓝 a))
    (he : ∀ᶠ n : ℕ in atTop, Real.log (z n) = b*Real.log n)
    (hc : ∀ᶠ n in l, (w n).factorial ≤ Lcount n) :
    ((a*b:ℝ):EReal) ≤ liminf (quotient z) l := by
  have ht := EReal.tendsto_coe.mpr ((rank_limit ha hz hw he).mono_left hl)
  rw [← ht.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hc,(hw.eventually_const_lt ha).filter_mono hl,
    (hz.eventually (eventually_gt_atTop 0)).filter_mono hl,
    (cast_top.eventually (eventually_gt_atTop 1)).filter_mono hl] with n h h1 h2 h3
  have hw0 : 0 < (w n:ℝ) := (div_pos_iff_of_pos_right h2).mp h1
  rw [quotient,EReal.coe_le_coe_iff,← mul_div_mul_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos h2 (Real.log_pos h3)).le
  apply (log_factorial_lower (Nat.cast_pos.mp hw0)).trans
  exact Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr h)

/-- liminf log L_n / (sqrt n * log n) ≥ 1/2. -/
theorem all_orders :
    ((1/2:ℝ):EReal) ≤ liminf (fun n : ℕ =>
      (↑(Real.log (Lcount n) / (Real.sqrt n * Real.log n)) : EReal)) atTop := by
  have he : ∀ᶠ n : ℕ in atTop, Real.log (root n) = (1/2:ℝ)*Real.log n := by
    apply Eventually.of_forall
    intro n;rw [root,Real.log_sqrt (by positivity)];ring
  have h := rank_liminf le_rfl (by norm_num : (0:ℝ)<1) root_top
    (inner_mul width_top width_ratio) he general_count
  rw [one_mul] at h;exact h

def primeOrders : Filter ℕ := atTop ⊓ principal {n : ℕ | Nat.Prime (n+1)}

lemma prime_infinite : primeOrders.NeBot := by
  apply frequently_iff_neBot.mp
  rw [frequently_atTop]
  intro n
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨p-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)]⟩

/-- liminf log L_n / (n * log n) ≥ 1/2 along n+1 prime. -/
theorem prime_orders :
    ((1/2:ℝ):EReal) ≤ liminf (fun n : ℕ =>
      (↑(Real.log (Lcount n) / ((n:ℝ) * Real.log n)) : EReal)) primeOrders := by
  letI := prime_infinite
  have he : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) = 1*Real.log n :=
    Eventually.of_forall fun _ => (one_mul _).symm
  have hc : ∀ᶠ n in primeOrders, (inner (halfN n)).factorial ≤ Lcount n :=
    eventually_inf_principal.mpr prime_count
  have h := rank_liminf (show primeOrders ≤ atTop from inf_le_left)
    (by norm_num : (0:ℝ)<1/2) cast_top (inner_mul half_top half_ratio) he hc
  rw [mul_one] at h;exact h

#print axioms maximum_error
#print axioms absolute_asymptotic
#print axioms relative_error
#print axioms relative_asymptotic
#print axioms ratio_to_one
#print axioms factorial_bound
#print axioms all_orders
#print axioms prime_orders

end Rates
end A403325
end
