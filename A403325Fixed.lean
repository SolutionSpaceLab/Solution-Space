import A403325Asymptotics

/-!
# A403325 — the maximum retained at a fixed first deviation

Hudi He. Developed with OpenAI Codex. Lean 4.19.0 and Mathlib v4.19.0.
Build A403325Asymptotics and its dependencies first.

Parameter r = 0 changes b. For r ≥ 1, the first changed row entry has index r-1.
Theorem class_maximum identifies the class optimum, and retention gives the limit
of its ratio to the unconstrained maximum. The explicit formulas are
subdiagonal_limit and row_limit.

We sum the normalized coefficient recurrence once. The unperturbed denominator
contributes a contraction on the two preceding terms. Each positive power of X
in the perturbation gives a shifted partial sum, up to a factor of ρ = φ⁻¹.
Changing the endpoint by a fixed number of terms costs a bounded amount,
so the limiting exponent only uses the perturbation evaluated at ρ and q = 0.
The majorant in track controls the error for all j ≤ n.
-/

noncomputable section
namespace A403325
open PowerSeries Finset

namespace Rates.Fixed
open Filter Topology goldenRatio Classes

/-! ### Exponential comparison sequence and positive majorant -/

def trial (z : ℝ) (n k : ℕ) := c * Real.exp (-(z*Q n))^k

def applyRec (q w : ℝ) (b : ℕ → ℝ) (j : ℕ) :=
  b j - t * (b (j-1) + b (j-2)) + w*q*∑ i ∈ range j, b i

lemma trial_le {z : ℝ} (hz : 0 ≤ z) (n k : ℕ) : |trial z n k| ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hz (qp n).le))
  rw [trial,abs_of_pos (mul_pos cp (pow_pos (Real.exp_pos _) _))]
  exact mul_le_one₀ cl (pow_pos (Real.exp_pos _) _).le (pow_le_one₀ (Real.exp_pos _).le h)

lemma trial_error {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) {n j : ℕ} (hn : 11 ≤ n)
    (hj : 3 ≤ j) (hj' : j ≤ n) :
    |applyRec (Q n) (D*z) (trial z n) j - t| ≤ 20*Q n := by
  let v := Real.exp (-(z*Q n))
  have hq := qp n
  have h0 : 0 ≤ z*Q n := mul_nonneg hz hq.le
  have hu := mul_le_mul_of_nonneg_right hz' hq.le
  have hp : 0 < v := Real.exp_pos _
  have hl : v ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
  have he : |-(z*Q n)| ≤ 1 := by rw [abs_neg,abs_of_nonneg h0];linarith [ql hn]
  have h1 : |v-1| ≤ 6*Q n := by
    apply (Real.abs_exp_sub_one_le he).trans
    rw [abs_neg,abs_of_nonneg h0];linarith
  have h2 : |v-1+z*Q n| ≤ 9*Q n^2 := by
    rw [← sub_neg_eq_add]
    apply (Real.abs_exp_sub_one_sub_id_le he).trans
    nlinarith [pow_le_pow_left₀ h0 hu 2]
  let b := trial z n
  have step (i : ℕ) : |b (i+1)-b i| ≤ 6*Q n := by
    rw [show b (i+1)-b i = b i * (v-1) by unfold b trial v;rw [pow_succ];ring,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (trial_le hz _ _)).trans h1
  have small : |b j-c+z*Q n*(∑ i ∈ range j,b i)| ≤ 9*Q n := by
    have id : b j-c+z*Q n*(∑ i ∈ range j,b i) =
        c * (∑ i ∈ range j, v^i) * (v-1+z*Q n) := by
      unfold b trial
      rw [← mul_sum]
      unfold v
      linear_combination -c * (geom_sum_mul (Real.exp (-(z*Q n))) j)
    rw [id,abs_mul,abs_mul c,abs_of_pos cp,abs_of_nonneg (sum_nonneg
      (fun (i : ℕ) (_ : i ∈ range j) => (pow_pos hp i).le))]
    have bound : ∑ i ∈ range j, v^i ≤ (j:ℝ) := by
      simpa using (sum_le_sum (s:=range j) (fun i _ => pow_le_one₀ (n:=i) hp.le hl))
    have h3 : (j:ℝ)*Q n ≤ 1 := by
      linarith [qs n,mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hj') hq.le]
    have h4 := (mul_le_of_le_one_left (sum_nonneg (fun (i : ℕ) (_ : i ∈ range j) =>
      (pow_pos hp i).le)) cl).trans bound
    apply (mul_le_mul h4 h2 (abs_nonneg _) (by positivity)).trans
    linarith [mul_le_mul_of_nonneg_right h3 hq.le]
  have h3 := step (j-1)
  have h4 := step (j-2)
  rw [show j-1+1=j by omega] at h3
  rw [show j-2+1=j-1 by omega] at h4
  have h5 : |2*b j-b (j-1)-b (j-2)| ≤ 18*Q n := by
    rw [abs_le];constructor <;> linarith [abs_le.mp h3,abs_le.mp h4]
  have id : applyRec (Q n) (D*z) b j - t =
      D*(b j-c+z*Q n*(∑ i ∈ range j,b i)) + t*(2*b j-b (j-1)-b (j-2)) := by
    unfold applyRec
    have hd := ct
    unfold D at hd ⊢
    linear_combination hd
  change |applyRec _ _ b _ - _| ≤ _
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul t,abs_of_pos dp,abs_of_pos tp]
  have du : D ≤ 1 := by unfold D;linarith [tp]
  linarith [mul_le_mul du small (abs_nonneg _) (by norm_num),
    mul_le_mul tl h5 (abs_nonneg _) (by norm_num)]

def major (q K : ℝ) (j : ℕ) := 4*(3/4:ℝ)^j + K*q*(1+24*q)^j

lemma major_sum {q K : ℝ} (hq : 0 < q) (hc : 0 ≤ K) (j : ℕ) :
    3*q*(∑ i ∈ range j, major q K i) ≤ 48*q + K*q*(1+24*q)^j/8 := by
  unfold major
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h1 : ∑ i ∈ range j, (3/4:ℝ)^i ≤ 4 := by
    linarith [geom_sum_mul_neg (3/4:ℝ) j,pow_pos (by norm_num : (0:ℝ)<3/4) j]
  have h2 := geom_sum_mul (1+24*q) j
  linarith [mul_le_mul_of_nonneg_left h1 hq.le,
    congrArg (fun a : ℝ => K*q*a) h2,mul_nonneg hc hq.le]

lemma major_step {q K : ℝ} (hq : 0 < q) (hc : 0 ≤ K) {j : ℕ} (hj : 3 ≤ j) :
    1/4*(major q K (j-1)+major q K (j-2)) +
      3*q*(∑ i ∈ range j, major q K i) + (K/4-48)*q ≤ major q K j := by
  let r := 1+24*q
  have hr : 1 ≤ r := by unfold r;linarith
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le j 1)) (mul_nonneg hc hq.le)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le j 2)) (mul_nonneg hc hq.le)
  have h3 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=j) hr) (mul_nonneg hc hq.le)
  have h4 : 1/4*(4*(3/4:ℝ)^(j-1)+4*(3/4:ℝ)^(j-2)) ≤ 4*(3/4:ℝ)^j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    rw [show i+2-1=i+1 by omega,Nat.add_sub_cancel,pow_add _ i 2,pow_succ _ i]
    linarith [pow_pos (by norm_num : (0:ℝ)<3/4) i]
  have h5 := major_sum hq hc j
  unfold major at *
  unfold r at *
  linarith [mul_nonneg hc hq.le]

/-! ### Accumulated error and convergence at the last coefficient -/

lemma track {z K : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) (hK : 0 ≤ K)
    {n : ℕ} (hn : 11 ≤ n) {b : ℕ → ℝ} (hb : ∀ i ≤ n, |b i| ≤ 1)
    (he : ∀ j, 3 ≤ j → j ≤ n → |applyRec (Q n) (D*z) b j - t| ≤ K*Q n)
    (j : ℕ) (hj : j ≤ n) :
    |b j-trial z n j| ≤ major (Q n) (4*(K+68)) j := by
  let L := 4*(K+68)
  have hL : 0 ≤ L := by unfold L;positivity
  have hq := qp n
  let f := trial z n
  let m := major (Q n) L
  change |b j-f j| ≤ m j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j < 3
    · apply (abs_sub _ _).trans
      apply (add_le_add (hb j hj) (trial_le hz n j)).trans
      apply le_add_of_le_of_nonneg _ (by unfold L;positivity)
      interval_cases j <;> norm_num
    have hj' : 3 ≤ j := by omega
    have hp := abs_le.mp (he j hj' hj)
    have ht := abs_le.mp (trial_error hz hz' hn hj' hj)
    have hr : |applyRec (Q n) (D*z) b j - applyRec (Q n) (D*z) f j| ≤ (L/4-48)*Q n := by
      unfold f L
      rw [abs_le];constructor <;> linarith
    have hs : |∑ i ∈ range j,(b i-f i)| ≤ ∑ i ∈ range j, m i := by
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun i hi => ih i (mem_range.mp hi) ((mem_range.mp hi).le.trans hj))
    have hm : |b (j-1)-f (j-1)+(b (j-2)-f (j-2))| ≤ m (j-1)+m (j-2) := by
      apply (abs_add_le _ _).trans
      exact add_le_add (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
    have hd : D*z ≤ 3 := by nlinarith [show D ≤ 1 by unfold D;linarith [tp]]
    have id : b j-f j =
        t*(b (j-1)-f (j-1)+(b (j-2)-f (j-2))) -
        D*z*Q n*(∑ i ∈ range j,(b i-f i)) +
        (applyRec (Q n) (D*z) b j-applyRec (Q n) (D*z) f j) := by
      rw [sum_sub_distrib];unfold applyRec;ring
    rw [id]
    apply (abs_add_le _ _).trans
    apply le_trans _ (major_step hq hL hj')
    apply add_le_add _ hr
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul (D*z*Q n),abs_of_pos tp,
      abs_of_nonneg (mul_nonneg (mul_nonneg dp.le hz) hq.le)]
    exact add_le_add (mul_le_mul tl hm (abs_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_right hd hq.le) hs (abs_nonneg _) (by positivity))

lemma finish {z K : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) (hK : 0 ≤ K)
    {b : ℕ → ℕ → ℝ}
    (he : ∀ᶠ n in atTop, (∀ i ≤ n, |b n i| ≤ 1) ∧
      ∀ j, 3 ≤ j → j ≤ n → |applyRec (Q n) (D*z) (b n) j - t| ≤ K*Q n) :
    Tendsto (fun n => b n n) atTop (𝓝 (c * Real.exp (-z))) := by
  have ha : Tendsto (fun n => b n n - trial z n n) atTop (𝓝 0) := by
    apply bound_limit (K:=16+4*(K+68)*Real.exp 24)
    filter_upwards [he,eventually_ge_atTop 11] with n he hn
    rw [sub_zero]
    apply (track hz hz' hK hn he.1 he.2 n le_rfl).trans
    have hq := qp n
    have hu := decay (show n=n-3+3 by omega)
    have h1 := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num) (Nat.sub_le n 3)
    have h2 : (1+24*Q n)^n ≤ Real.exp 24 := by
      have ha : 1+24*Q n ≤ Real.exp (24*Q n) := by linarith [Real.add_one_le_exp (24*Q n)]
      apply (pow_le_pow_left₀ (by positivity) ha n).trans
      rw [← Real.exp_nat_mul,Real.exp_le_exp]
      linarith [qs n]
    unfold major
    linarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(K+68)*Q n by positivity)]
  have hb : Tendsto (fun n => trial z n n) atTop (𝓝 (c * Real.exp (-z))) := by
    have e (n : ℕ) : trial z n n = c * Real.exp (-z + z*Q n) := by
      rw [trial,← Real.exp_nat_mul]
      congr 2
      linear_combination -z * qs n
    simp_rw [e]
    simpa [Function.comp_def] using ((Real.continuous_exp.tendsto _).comp
      ((limit_Q.const_mul z).const_add (-z))).const_mul c
  simpa using ha.add hb

/-! ### Partial sums of coefficients scaled by powers of ρ -/

def coef (G : Series) (i : ℕ) : ℝ := (atQ i G:ℝ)*u^i
def part (G : Series) (j : ℕ) : ℝ := ∑ i ∈ range j, coef G i

lemma part_step (G : Series) (j : ℕ) : part G (j+1) = part G j + coef G j :=
  sum_range_succ _ _

lemma padd (G H : Series) (j : ℕ) : part (G+H) j = part G j + part H j := by
  simp [part,coef,add_mul,sum_add_distrib]

lemma psub (G H : Series) (j : ℕ) : part (G-H) j = part G j - part H j := by
  simp [part,coef,sub_mul,sum_sub_distrib]

lemma pconst (a : ℚ) (G : Series) (j : ℕ) : part (C ℚ a*G) j = (a:ℝ)*part G j := by
  simp [part,coef,atQ,coeff_C_mul,mul_assoc,mul_sum]

lemma shift (G : Series) (j m : ℕ) : part (G * X^m) j = u^m * part G (j-m) := by
  induction j with
  | zero => simp [part]
  | succ j ih =>
    rw [part_step,ih,coef,atQ,coeff_mul_X_pow']
    split_ifs with h
    · rw [show j+1-m=j-m+1 by omega,part_step,coef,atQ,
        show u^j=u^m*u^(j-m) by rw [← pow_add,Nat.add_sub_of_le h]]
      ring
    · rw [show j+1-m=0 by omega,show j-m=0 by omega]
      simp

def boundedByOne (n : ℕ) (G : Series) := ∀ i ≤ n, |coef G i| ≤ 1

lemma psum {G : Series} {j n : ℕ} (hb : boundedByOne n G) (hj : j ≤ n) :
    |part G j| ≤ j := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=range j) (fun i h => hb i ((mem_range.mp h).le.trans hj))

lemma pdelta {G : Series} {j n : ℕ} (hb : boundedByOne n G) (hj : j ≤ n) (m : ℕ) :
    |part G (j-m)-part G j| ≤ m := by
  let d := j-(j-m)
  have eq := sum_range_add (coef G) (j-m) d
  rw [show j-m+d=j by unfold d;omega] at eq
  unfold part
  rw [eq,← sub_sub,sub_self,zero_sub,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  have hh := sum_le_sum (s:=range d) (fun i h => hb (j-m+i) (by
    have := mem_range.mp h;unfold d at this;omega))
  apply hh.trans
  simpa using (Nat.cast_le (α:=ℝ)).mpr (show d ≤ m by unfold d;omega)

def kernel0 : Series := 1-C ℚ 2*X+X^3

lemma pbase (G : Series) {j : ℕ} (hj : 3 ≤ j) :
    part (kernel0 * G) (j+1) = coef G j - t * (coef G (j-1)+coef G (j-2)) := by
  rw [kernel0,add_mul,sub_mul,one_mul,mul_assoc,mul_comm X G,mul_comm (X^3) G,
    padd,psub,pconst,show part (G*X) (j+1) = u*part G (j+1-1) by simpa using shift G (j+1) 1,
    shift,Nat.add_sub_cancel,show j+1-3 = j-2 by omega,part_step]
  have h1 := part_step G (j-1)
  have h2 := part_step G (j-2)
  rw [show j-1+1=j by omega] at h1
  rw [show j-2+1=j-1 by omega] at h2
  push_cast
  rw [h1,h2,← show t = u^3 from rfl,te]
  ring

/-! ### Stability under fixed shifts and multiplication by 1 - q -/

/-- Summation against a perturbed denominator term costs a bounded error,
uniformly in the truncation index and in the bounded coefficient sequence. -/
def Approx (F : ℚ → Series) (w : ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 11 ≤ n → ∀ j ≤ n, ∀ G, boundedByOne n G →
    |part (F (qn n)*G) (j+1)-w*part G j| ≤ K

namespace Approx

variable {F H : ℚ → Series} {w v : ℝ}

lemma add (hf : Approx F w) (hh : Approx H v) :
    Approx (fun q => F q + H q) (w+v) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,fb⟩ := hh
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  intro n hn j hj G hG
  dsimp only
  rw [add_mul,padd,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (fa n hn j hj G hG) (fb n hn j hj G hG))

lemma sub (hf : Approx F w) (hh : Approx H v) :
    Approx (fun q => F q - H q) (w-v) := by
  obtain ⟨a,ha,fa⟩ := hf
  obtain ⟨b,hb,fb⟩ := hh
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  intro n hn j hj G hG
  dsimp only
  rw [sub_mul,psub,sub_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (fa n hn j hj G hG) (fb n hn j hj G hG))

lemma mono (i : ℕ) : Approx (fun _ => X^(i+1)) (u^(i+1)) := by
  refine ⟨i,Nat.cast_nonneg _,?_⟩
  intro n _ j hj G hG
  dsimp only
  rw [mul_comm (X^(i+1)),shift,Nat.add_sub_add_right,← mul_sub,abs_mul,
    abs_of_pos (pow_pos up _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ up.le ul)).trans (pdelta hG hj i)

lemma d (hf : Approx F w) : Approx (fun q => C ℚ (1-q) * F q) w := by
  obtain ⟨a,ha,fa⟩ := hf
  refine ⟨a+|w|,by positivity,?_⟩
  intro n hn j hj G hG
  dsimp only
  rw [mul_assoc,pconst]
  push_cast
  have hq := qp n
  have hl : |1-Q n| ≤ 1 := by rw [abs_le];constructor <;> linarith [ql hn]
  have hd : |Q n*part G j| ≤ 1 := by
    rw [abs_mul,abs_of_pos hq]
    apply (mul_le_mul_of_nonneg_left (psum hG hj) hq.le).trans
    linarith [qs n,mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hj) hq.le]
  change |(1-Q n)*_-_| ≤ _
  rw [show (1-Q n)*part (F (qn n)*G) (j+1)-w*part G j =
    (1-Q n)*(part (F (qn n)*G) (j+1)-w*part G j) - w*(Q n*part G j) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul w]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hl).trans (fa n hn j hj G hG))
    (mul_le_of_le_one_right (abs_nonneg _) hd)

end Approx

/-! ### The first four coefficients of the numerator -/

lemma numerator (q : ℚ) {a : ℕ} (ha : a ≤ 1) {j : ℕ} (hj : 3 ≤ j) :
    part (PowerSeries.mk (numer q a)) (j+1) =
      1-(dval q a:ℝ)*u-(dval q a:ℝ)^2*u^2+(dval q a:ℝ)^3*u^3 := by
  induction j,hj using Nat.le_induction with
  | base => norm_num [part,coef,atQ,coeff_mk,sum_range_succ,numer,show a ≠ 3 by omega];ring
  | succ j hj ih =>
    rw [part_step,ih,coef,atQ,coeff_mk]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp [numer]

lemma num_error {n a j : ℕ} (hn : 11 ≤ n) (ha : a ≤ 1) (hj : 3 ≤ j) :
    |part (PowerSeries.mk (numer (qn n) a)) (j+1) - t| ≤ 6*Q n := by
  let d := (dval (qn n) a:ℝ)
  have hq := qp n
  have h : 1-Q n ≤ d ∧ d ≤ 1 := by
    unfold d dval Q
    interval_cases a <;> push_cast <;> constructor <;> linarith [show 0 < (qn n:ℝ) from hq]
  have hd : 0 ≤ d := by linarith [ql hn]
  have hpow (k : ℕ) : |(1-d^k)*u^k| ≤ (k:ℝ)*Q n := by
    have hh : 1-d^k ≤ (k:ℝ)*Q n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,Nat.cast_succ]
        nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr h.2) (pow_le_one₀ (n:=k) hd h.2)]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hd h.2)),abs_of_pos (pow_pos up _)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr (pow_le_one₀ hd h.2)) (pow_le_one₀ up.le ul)).trans hh
  have h1 := abs_le.mp (hpow 1)
  have h2 := abs_le.mp (hpow 2)
  have h3 := abs_le.mp (hpow 3)
  norm_num at h1 h2 h3
  rw [numerator _ ha hj,t]
  change |1-d*u-d^2*u^2+d^3*u^3-u^3| ≤ _
  rw [abs_le];constructor <;> linarith [u2]

/-! ### Convergence for a perturbed denominator -/

theorem perturbed_limit {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3)
    {F : ℚ → Series} (hf : Approx F (D*z)) {a : ℕ} (ha : a ≤ 1)
    (G : ℚ → Series) (hg : ∀ q, (kernel0 + C ℚ q*F q)*G q = PowerSeries.mk (numer q a))
    (hb : ∀ᶠ n in atTop, boundedByOne n (G (qn n))) :
    Tendsto (fun n => coef (G (qn n)) n) atTop (𝓝 (c * Real.exp (-z))) := by
  obtain ⟨K,hK,hf⟩ := hf
  apply finish hz hz' (K:=6+K) (b:=fun n => coef (G (qn n))) (by positivity)
  filter_upwards [hb,eventually_ge_atTop 11] with n hb hn
  refine ⟨hb,?_⟩
  intro j hj hj'
  have he := num_error hn ha hj
  rw [← hg,add_mul,mul_assoc (C ℚ _),padd,pconst,pbase _ hj] at he
  have h := hf n hn j hj' _ hb
  have id : applyRec (Q n) (D*z) (coef (G (qn n))) j - t =
      (coef (G (qn n)) j - t*(coef (G (qn n)) (j-1)+coef (G (qn n)) (j-2)) +
        Q n*part (F (qn n)*G (qn n)) (j+1)-t) -
      Q n*(part (F (qn n)*G (qn n)) (j+1) - D*z*part (G (qn n)) j) := by
    unfold applyRec part;ring
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (qp n),add_mul 6 K,mul_comm K]
  exact add_le_add he (mul_le_mul_of_nonneg_left h (qp n).le)

/-! ### Evaluating the two perturbations at q = 0 and X = ρ -/

def rowTerm (i : ℕ) (_ : ℚ) : Series := X + X^(i+1)*(1-X^2)*mask

def subTerm (q : ℚ) : Series :=
  let d := C ℚ (1-q)
  X + 2*d*X^2 - (1+d)*X^3 - d^3*X^4

def exponent (r : ℕ) := rate + c*u^(r+1)

lemma w_eq (r : ℕ) : D*exponent r = u+t*u^(r+1) := by
  rw [exponent,mul_add,rt,← mul_assoc,ct]

lemma row_approx (i : ℕ) : Approx (rowTerm i) (D*exponent (i+1)) := by
  have hx := Approx.mono 0
  have a (k : ℕ) := (Approx.mono k).sub (Approx.mono (k+1))
  have b (k : ℕ) := (a k).sub (a (k+2))
  have h := hx.add ((b i).sub (b (i+2)))
  rw [w_eq]
  convert h using 1
  · funext q
    simp only [rowTerm,mask_form,pow_add]
    ring
  · have ht : (1-u)*(1-u^2)=t := by rw [u2];nlinarith [te,u2]
    have hu : 1-u^2=u := by rw [u2];ring
    simp only [pow_add,pow_one]
    linear_combination -u^i*u*(1-u^2)*ht - u^i*u*t*hu

lemma sub_approx : Approx subTerm (D*exponent 0) := by
  have h := ((((Approx.mono 0).add (Approx.mono 1).d).add (Approx.mono 1).d).sub
    ((Approx.mono 2).add (Approx.mono 2).d)).sub (Approx.mono 3).d.d.d
  rw [w_eq]
  convert h using 1
  · funext q
    unfold subTerm
    ring
  · norm_num
    unfold t
    linear_combination 2*u^2*u2

/-! ### Exact denominator for an interior exchange -/

lemma raw_eq (q : ℚ) {a : ℕ} (ha : a ≤ 3) :
    (1-ker (lag q a))*gen (raw q a) = PowerSeries.mk (numer q a) := by
  simpa only [series,recs,lag,initNum,if_pos ha,entry_eq q ha] using series_eq q a

lemma base_eq (q : ℚ) : mask*(1-ker (raw q 0)) = kernel0+C ℚ q*X := by
  have h := raw_eq q (show 0 ≤ 3 by decide)
  have e : PowerSeries.mk (numer q 0) = mask := mask_eq q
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
  rw [← e,← h,mul_assoc,mul_comm (gen _),gen_id,mul_one,den,kernel0,map_sub]
  ring

def edited (q : ℚ) (i j : ℕ) := raw q 0 j + (if j=i then -q else if j=i+2 then q else 0)

lemma edit_ker (q : ℚ) (i : ℕ) :
    ker (edited q i) = ker (raw q 0) - C ℚ q * (1-X^2) * X^(i+1) := by
  have h : PowerSeries.mk (edited q i) = PowerSeries.mk (raw q 0) - C ℚ q * (X^i-X^(i+2)) := by
    apply PowerSeries.ext
    intro j
    rw [coeff_mk,map_sub,coeff_mk,coeff_C_mul,map_sub,coeff_X_pow,coeff_X_pow,edited]
    split_ifs <;> first | omega | ring
  rw [ker,ker,h,pow_add,pow_succ];ring

lemma row_eq (i : ℕ) (q : ℚ) :
    (kernel0+C ℚ q*rowTerm i q)*gen (edited q i) = PowerSeries.mk (numer q 0) := by
  have h : kernel0+C ℚ q*rowTerm i q = mask*(1-ker (edited q i)) := by
    rw [edit_ker,rowTerm]
    linear_combination -(base_eq q)
  rw [h,mul_assoc,gen_id,mul_one]
  exact (mask_eq q).symm

/-! ### Exact denominator for the change of b -/

lemma sub_eq (q : ℚ) :
    (kernel0+C ℚ q*subTerm q)*gen (raw q 1) = PowerSeries.mk (numer q 1) := by
  have den : ker (lag q 1) = C ℚ (2-q)*X - C ℚ (2*q*(1-q))*X^2 -
      C ℚ ((1-q)^2)*X^3 + C ℚ (q*(1-q)^3)*X^4 := by
    apply PowerSeries.ext
    intro k
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff,ker]
    | succ i =>
      rw [ker,← pow_one (X : Series),coeff_mul_X_pow,coeff_mk,pow_one]
      simp only [map_add,map_sub,coeff_C_mul,coeff_X,coeff_X_pow]
      by_cases h : i < 6
      · interval_cases i <;> norm_num [lag,err,dot,raw,numer,dval,digit,sum_range_succ] <;> ring
      · rw [lag_zero (by decide) _ _ (by omega)]
        simp [coeff_C,show i+1 ≠ 3 by omega,show i+1 ≠ 1 by omega,show i ≠ 0 by omega,
          show i+1 ≠ 2 by omega,show i+1 ≠ 4 by omega]
  have h : kernel0+C ℚ q*subTerm q = 1-ker (lag q 1) := by
    rw [den,kernel0,subTerm]
    simp only [map_sub,map_mul,map_pow,map_one,map_ofNat]
    ring
  rw [h]
  exact raw_eq _ (by decide)

/-! ### Agreement with the legal determinant problem up to order n -/

def entries (q : ℚ) : ℕ → ℕ → ℚ
  | 0 => raw q 1
  | i+1 => edited q i

def candidate (n r : ℕ) := value n (bestB n r) (bestRow n r)

lemma agree {n r : ℕ} (hn : 11 ≤ n) (hr : r+1 < n) (j : ℕ) (hj : j < n) :
    entries (qn n) r j = code (bestB n r * qn n) (qn n) (bestRow n r) j := by
  cases r with
  | zero =>
    have h := alt_eq (j:=1) (by omega : 10 ≤ n) (by decide) hj
    simpa [alt,dn,entries,bestB,bestRow] using h.symm
  | succ i =>
    have hi : i+2 < n := by omega
    have h := swap_diff hi j
    rw [alt_eq (by omega) (by decide) hj] at h
    simpa [bestB,bestRow,hi,qscale,entries,edited,changed] using h.symm

lemma prefix_eq {n r : ℕ} (hn : 11 ≤ n) (hr : r+1 < n) (k : ℕ) (hk : k ≤ n) :
    atQ k (gen (entries (qn n) r)) =
      atQ k (gen (code (bestB n r * qn n) (qn n) (bestRow n r))) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [gen_step,gen_step]
      exact dot_congr (fun i hi => agree hn hr i (by omega))
        (fun i hi => ih i (by omega) (by omega))

lemma legal {n r : ℕ} (hn : 11 ≤ n) (hr : r+1 < n) :
    Legal n (bestB n r) (bestRow n r) := by
  cases r with
  | zero => exact (y_attained hn).1
  | succ i =>
    have hi : i+2 < n := by omega
    simpa [bestB,bestRow,hi] using (legal_change hn hi).1

lemma candidate_bound (r : ℕ) :
    ∀ᶠ n in atTop, boundedByOne n (gen (entries (qn n) r)) := by
  filter_upwards [eventually_ge_atTop 11,eventually_gt_atTop (r+1)] with n hn hr
  intro k hk
  have h := legal hn hr
  have hd := mul_nonneg (Nat.cast_nonneg (α:=ℚ) (bestB n r)) (qnpos n).le
  have hl := bounded _ _ h.bmax
  have hc := (coarse hd hl k (a:=code (bestB n r * qn n) (qn n) (bestRow n r))
    (fun i hi => code_unit h i (by omega))).trans (fib_mono hd hl k)
  have he : |(atQ k (gen (entries (qn n) r)):ℝ)| ≤ (fib 1 k:ℝ) := by
    rw [prefix_eq hn hr _ hk];exact_mod_cast hc
  rw [coef,abs_mul,abs_of_pos (pow_pos up k)]
  apply (mul_le_mul_of_nonneg_right (he.trans (fib_bound _)) (pow_pos up k).le).trans
  rw [u,← mul_pow,mul_inv_cancel₀ gold_ne_zero,one_pow]

lemma candidate_scale {n r : ℕ} (hn : 11 ≤ n) (hr : r+1 < n) :
    (candidate n r:ℝ) / (((n:ℝ)+1)*φ)^n = coef (gen (entries (qn n) r)) n := by
  rw [coef,prefix_eq hn hr n le_rfl,scaled,candidate,u,qn]
  push_cast;rw [mul_pow,inv_pow,div_pow (1:ℝ),one_pow];ring

/-! ### Class maxima and limiting fractions -/

lemma candidate_limit (r : ℕ) :
    Tendsto (fun n : ℕ => (candidate n r:ℝ) / (((n:ℝ)+1)*φ)^n) atTop
      (𝓝 (c * Real.exp (-exponent r))) := by
  have hz : 0 ≤ exponent r := add_nonneg rp.le (mul_nonneg cp.le (pow_pos up _).le)
  have hz' : exponent r ≤ 3 := by
    unfold exponent
    linarith [rl,mul_le_one₀ cl (pow_pos up (r+1)).le (pow_le_one₀ up.le ul)]
  suffices h : Tendsto (fun n => coef (gen (entries (qn n) r)) n) atTop
      (𝓝 (c * Real.exp (-exponent r))) by
    apply h.congr'
    filter_upwards [eventually_ge_atTop 11,eventually_gt_atTop (r+1)] with n hn hr
    exact (candidate_scale hn hr).symm
  cases r with
  | zero =>
    exact perturbed_limit hz hz' sub_approx (by decide : 1 ≤ 1)
      (fun q => gen (raw q 1)) sub_eq (candidate_bound 0)
  | succ i =>
    exact perturbed_limit hz hz' (row_approx i) (by decide : 0 ≤ 1)
      (fun q => gen (edited q i)) (row_eq i) (candidate_bound (i+1))

/-- For fixed r, the best determinant with first deviation r retains
exp(-ρ^(r+1)/√5) of the unconstrained maximum in the limit. -/
theorem retention (r : ℕ) :
    Tendsto (fun n => (candidate n r:ℝ) / solution n) atTop
      (𝓝 (Real.exp (-(u^(r+1)/Real.sqrt 5)))) := by
  have h := (candidate_limit r).div maximum_asymptotic main_pos.ne'
  have id : c * Real.exp (-exponent r) / mainConstant =
      Real.exp (-(u^(r+1)/Real.sqrt 5)) := by
    rw [show mainConstant = c*Real.exp (-rate) by unfold mainConstant c;ring,
      mul_div_mul_left _ _ cp.ne',← Real.exp_sub]
    congr 1;unfold exponent c;ring
  rw [id] at h
  apply h.congr'
  filter_upwards with n
  have hp : (((n:ℝ)+1)*φ)^n ≠ 0 :=
    (pow_pos (mul_pos (by positivity) gold_pos) n).ne'
  exact div_div_div_cancel_right₀ hp _ _

/-- The class contains the stated maximizer, for all sufficiently large orders. -/
theorem class_maximum (r : ℕ) :
    ∀ᶠ n in atTop, IsGreatest {v : ℚ | ∃ b a, Legal n b a ∧ Deviates n b a r ∧
      value n b a = v} (candidate n r) := by
  filter_upwards [eventually_ge_atTop 11,eventually_gt_atTop r] with n hn hr
  obtain ⟨hl,hd,hm⟩ := unique_class hn hr
  refine ⟨⟨_,_,hl,hd,rfl⟩,?_⟩
  rintro _ ⟨b,a,hb,ha,rfl⟩
  exact (hm b a hb ha).1

/-- The changed-subdiagonal optimum Y. -/
theorem subdiagonal_limit :
    Tendsto (fun n => (value n n (zig n 1):ℝ) / solution n) atTop
      (𝓝 (Real.exp (-(u/Real.sqrt 5)))) := by
  simpa [candidate,bestB,bestRow] using retention 0

/-- The interior optimum V_r, with row entries r-1 and r+1 exchanged. -/
theorem row_limit (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n => (value n (n+1) (change n (r-1)):ℝ) / solution n) atTop
      (𝓝 (Real.exp (-(u^(r+1)/Real.sqrt 5)))) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply (retention (i+1)).congr'
  filter_upwards [eventually_gt_atTop (i+2)] with n hn
  simp [candidate,bestB,bestRow,hn]

#print axioms candidate_limit
#print axioms retention
#print axioms class_maximum
#print axioms subdiagonal_limit
#print axioms row_limit

end Rates.Fixed
end A403325
end
