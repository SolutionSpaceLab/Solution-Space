import A403325Gap
import A403325ClassCert

/-!
# A403325 — first deviations, exact crossings and distinct determinants

Hudi He. Developed with OpenAI Codex. Lean 4.19.0 and Mathlib v4.19.0.

Build A403325, then A403325Gap and A403325ClassCert, then this module.
The certificates use native_decide. The main statements are in A403325.Classes.

* exhaustive and unique_class give the complete classification. Parameter
  index 0 denotes the subdiagonal b. Parameter index i+1 is row index i.
* class_order compares successive interior classes and gives the exact
  crossing with the best changed subdiagonal via boundary.
* one_gap gives the loss formula, gap_short the short-suffix special case,
  and sharp_window the resulting exclusion threshold.
* A403325.Stable.no_ties gives two explicit arithmetic tests for a suffix
  of m positions. It has no native_decide dependency.

The proof uses a common lower series L. Multiplying by the numerator mask
allows one convolution argument to control all positions for n at least 80.
The smaller orders use the finite interval certificates in A403325ClassCert.
-/

noncomputable section
namespace A403325
open PowerSeries Finset

namespace Classes

/-- j=1,2,3 are the old comparisons. j=4 is a common lower series,
    j=5 is the first admissible change of the row. -/
def adjust (q : ℚ) (j i : ℕ) :=
  if j=4 then -q else if i=0 then -q else if i=2 then q else 0

def entry (q : ℚ) (j i : ℕ) :=
  if j ≤ 3 then raw q j i else raw q 0 i + adjust q j i

def series (q : ℚ) (j : ℕ) := gen (entry q j)
def terms (q : ℚ) (j k : ℕ) := atQ k (series q j)
def initNum (q : ℚ) (j : ℕ) := numer q (if j ≤ 3 then j else 0)
def recs (q : ℚ) (j : ℕ) := err (entry q j) (initNum q j)

lemma entry_eq (q : ℚ) {j : ℕ} (h : j ≤ 3) : entry q j = raw q j := by
  funext i; rw [entry,if_pos h]

lemma terms_eq (q : ℚ) {j : ℕ} (h : j ≤ 3) : terms q j = model q j := by
  funext i; simp [terms,series,entry_eq q h,model]

lemma zero_high (q : ℚ) (j : ℕ) (i : ℕ) (hi : 6 ≤ i) : recs q j i = 0 := by
  by_cases h : j ≤ 3
  · simpa [recs,initNum,entry_eq q h,h,lag] using lag_zero h q i hi
  have h0 := lag_zero (by decide : 0 ≤ 3) q i hi
  have hr (a : Seq) : dot a (numer q 0) i =
      a i - a (i-1) - a (i-2) + a (i-3) := by
    rw [dot_swap,dot,← sum_subset (s₁:=range 4) (range_mono (by omega))]
    · norm_num [sum_range_succ,numer,dval]; ring
    · intro k _ hk
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ k by simpa using hk)
      rw [numer,zero_mul]
  simp only [lag,err,hr] at h0
  simp only [recs,err,initNum,if_neg h,hr,entry,adjust,show i≠0 by omega,
    show i≠2 by omega,show i-1≠0 by omega,show i-1≠2 by omega,
    show i-2≠0 by omega,show i-2≠2 by omega,show i-3≠0 by omega,
    show i-3≠2 by omega,if_false]
  split_ifs <;> linarith

lemma op_coeff (r : Seq) (hr : ∀ i, 6 ≤ i → r i = 0) (F : Series) (k : ℕ) :
    atQ (k+6) ((1-ker r)*F) = op r (fun j => atQ j F) k := by
  rw [sub_mul,one_mul,map_sub,kern_mul,← sum_subset (s₁:=range 6) (range_mono (by omega))]
  · simp only [sum_range_succ,sum_range_zero,zero_add,op]
    simp
  · intro i _ hi;rw [hr i (by simpa using hi),zero_mul]

lemma series_eq (q : ℚ) (j : ℕ) :
    (1-ker (recs q j))*series q j = PowerSeries.mk (initNum q j) := by
  rw [sub_mul,one_mul]
  apply PowerSeries.ext
  intro i
  rw [map_sub,coeff_mk]
  cases i with
  | zero => simp [series,ker,initNum,numer,coeff_zero_eq_constantCoeff,gen]
  | succ k =>
    rw [kern_mul]
    exact sub_eq_iff_eq_add.mpr (residual (entry q j) (initNum q j) rfl k)

lemma series_rec (q : ℚ) (j k : ℕ) : op (recs q j) (terms q j) k = 0 := by
  unfold terms
  rw [← op_coeff _ (zero_high q j),series_eq,coeff_mk,initNum,numer]

def L (q : ℚ) := series q 4
def mask : Series := PowerSeries.mk (numer 0 0)
def U (q : ℚ) := mask * L q * L q
def uSeq (q : ℚ) (i : ℕ) := atQ i (U q)
def cSeq (q : ℚ) (k : ℕ) := terms q 4 (k+2) - terms q 4 k

lemma c_rec (q : ℚ) (k : ℕ) : op (recs q 4) (cSeq q) k = 0 := by
  have e := series_rec q 4 (k+2)
  have h := series_rec q 4 k
  unfold op cSeq
  unfold op at e h
  linear_combination e-h

lemma mask_eq (q : ℚ) : PowerSeries.mk (initNum q 4) = mask := by
  apply PowerSeries.ext; intro k;rw [mask,coeff_mk,coeff_mk]
  match k with
  | 0 | 1 | 2 | 3 | _+4 => norm_num [initNum,numer,dval]

lemma mask_form : mask = (1-X)*(1-X^2) := by
  rw [show (1-X : Series)*(1-X^2) = 1-X-X^2+X^3 by ring]
  apply PowerSeries.ext
  intro i
  rw [mask,coeff_mk,map_add,map_sub,map_sub,coeff_one,coeff_X,coeff_X_pow,coeff_X_pow]
  match i with
  | 0 | 1 | 2 | 3 => norm_num [numer,dval]
  | k+4 => simp [numer,show k+4 ≠ 3 by omega,show k+4 ≠ 2 by omega]

lemma product_degree {F G : Series} {a b : ℕ} (hf : ∀ i, a < i → atQ i F = 0)
    (hg : ∀ i, b < i → atQ i G = 0) (i : ℕ) (hi : a+b < i) : atQ i (F*G) = 0 := by
  rw [conv]
  apply sum_eq_zero
  intro j _
  by_cases h : a < j
  · rw [hf j h,zero_mul]
  · rw [hg (i-j) (by omega),mul_zero]

lemma u_rec (q : ℚ) (k : ℕ) :
    op (recs q 4) (op (recs q 4) (uSeq q)) k = 0 := by
  let D := 1-ker (recs q 4)
  have e : D * L q = mask := (series_eq q 4).trans (mask_eq q)
  have eid : D*(D*U q) = mask * mask * mask := by
    unfold U
    rw [show D*(D*(mask*L q*L q)) = mask*(D*L q)*(D*L q) by ring,e]
  have h (i : ℕ) (hi : 3 < i) : atQ i mask = 0 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
    rw [mask,coeff_mk,numer]
  have hh := product_degree (product_degree h h) h (k+6+6) (by omega)
  rw [← eid] at hh
  have e1 : op (recs q 4) (uSeq q) = fun i => atQ (i+6) (D*U q) :=
    funext (fun i => (op_coeff _ (zero_high q 4) _ i).symm)
  rw [e1]
  rw [show D = 1-ker (recs q 4) from rfl,op_coeff _ (zero_high q 4)] at hh
  exact hh

def delta (q : ℚ) (a b k : ℕ) := terms q a k - terms q b k
def forcing (q : ℚ) (a b : ℕ) := op (recs q b) (terms q a)

lemma forcing_rec (q : ℚ) (a b k : ℕ) :
    op (recs q a) (forcing q a b) k = 0 := by
  rw [forcing,op_commute]
  have h : op (recs q a) (terms q a) = fun _ => 0 := funext (series_rec q a)
  rw [h];simp [op]

lemma delta_rec (q : ℚ) (a b k : ℕ) :
    op (recs q b) (delta q a b) k = forcing q a b k := by
  have h := series_rec q b k
  unfold forcing op delta
  unfold op at h
  linear_combination -h

open Cert

def adjP (j i : ℕ) : P :=
  if j=4 then [0,-1] else if i=0 then [0,-1] else if i=2 then [0,1] else [0]

def entryP (j i : ℕ) := if j ≤ 3 then input j i else plus (input 0 i) (adjP j i)
def initP (j : ℕ) := num (if j ≤ 3 then j else 0)
def recP (j i : ℕ) := minus (dotP (entryP j) (initP j) i) (initP j (i+1))

lemma entry_eval (q : ℚ) (j i : ℕ) : ev q (entryP j i) = entry q j i := by
  unfold entryP entry
  split
  · exact input_eval _ _ _
  · rw [ev_plus,input_eval];congr 1
    unfold adjP adjust;split_ifs <;> simp [ev]

lemma rec_eval (q : ℚ) (j i : ℕ) : ev q (recP j i) = recs q j i := by
  simp only [recP,ev_minus,dotP_eval,entry_eval,initP,num_eval,recs,err,initNum]

def tableP (j : ℕ) : ℕ → List P
  | 0 => [[1]]
  | k+1 =>
    let v := tableP j k
    v ++ [dotP (entryP j) (fun i => v.getD i []) k]

lemma lenP (j n : ℕ) : (tableP j n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tableP,ih]

lemma readP (q : ℚ) (j n i : ℕ) (hi : i ≤ n) :
    ev q ((tableP j n).getD i []) = terms q j i := by
  induction n generalizing i with
  | zero =>
    have : i=0 := by omega
    subst i
    change ev q [1] = atQ 0 (gen (entry q j))
    rw [ev_const,gen_zero]
  | succ n ih =>
    rw [tableP,List.getD_eq_getElem?_getD]
    by_cases h : i ≤ n
    · rw [List.getElem?_append_left (by rw [lenP];omega)]
      exact ih i h
    · have e : i = n+1 := by omega
      subst i
      rw [List.getElem?_append_right (by rw [lenP]),lenP,Nat.sub_self]
      change ev q (dotP (entryP j) (fun i => (tableP j n).getD i []) n) =
        terms q j (n+1)
      rw [dotP_eval,terms,series,gen_step]
      exact dot_congr (fun i _ => entry_eval _ _ _) (fun i hi => ih i hi)


def seqP (j k : ℕ) := (tableP j k).getD k []

lemma seq_eval (q : ℚ) (j k : ℕ) : ev q (seqP j k) = terms q j k := readP _ _ _ _ le_rfl

def up (k : ℕ) := dotP (dotP (num 0) (seqP 4)) (seqP 4) k
def cp (k : ℕ) := minus (seqP 4 (k+2)) (seqP 4 k)
def dp (a b k : ℕ) := minus (seqP a k) (seqP b k)
def opP (j : ℕ) (f : ℕ → P) (k : ℕ) :=
  minus (f (k+6)) (dotP (recP j) (fun i => f (k+i)) 5)

lemma eval_op (q : ℚ) (j : ℕ) (f : ℕ → P) (k : ℕ) :
    ev q (opP j f k) = op (recs q j) (fun i => ev q (f i)) k := by
  simp [opP,ev_minus,dotP_eval,rec_eval,op,dot,sum_range_succ]

lemma eval_up (q : ℚ) (k : ℕ) : ev q (up k) = uSeq q k := by
  simp only [up,dotP_eval,num_eval,seq_eval,uSeq,U,conv,mask,coeff_mk,terms,L,dot]
  have h (i : ℕ) : numer q 0 i = numer 0 0 i := by
    match i with
    | 0 | 1 | 2 | 3 | _+4 => norm_num [numer,dval]
  simp only [h]

def factorP (j : ℕ) (r : ℚ) : ℕ → P
  | 0 => minus (recP j 0) [r]
  | k+1 => plus (scale r (factorP j r k)) (recP j (k+1))

lemma factor_eval (q : ℚ) (j : ℕ) (r : ℚ) (k : ℕ) :
    ev q (factorP j r k) = factor (recs q j) r k := by
  induction k with
  | zero => simp [factor,factorP,rec_eval]
  | succ k ih => simp [factor,factorP,rec_eval,ih]

def shrink : P → P
  | [] => []
  | a::l => a :: scale (3/4) (shrink l)

def okP (p : P) := positive (shrink p)

lemma ok {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) {p : P} (h : okP p = true) : 0 < ev q p := by
  have he : ev (4*q/3) (shrink p) = ev q p := by
    clear h
    induction p with
    | nil => rfl
    | cons a l ih => rw [shrink,ev,ev_scale,ih,ev];ring
  rw [← he]
  exact valid (by positivity) (by linarith) h

def seed (f : ℕ → P) (s : ℕ) (c r : ℚ) :=
  okP (minus (f s) [c]) &&
    (List.range 5).all (fun i => okP (minus (f (s+i+1)) (scale r (f (s+i)))))

def factors (j : ℕ) (r : ℚ) := (List.range 6).all (fun k => okP (factorP j r k))

def pace : ℚ := 789/500

def since (a : ℕ) := if a=5 then 30 else 14

def duel (a b : ℕ) :=
  seed (opP b (seqP a)) 8 0 (3/2) && seed (dp a b) (since a) 0 (3/2)

open Cert

theorem checks :
    (∀ j < 6, 1 ≤ j → factors j (3/2) = true) ∧ factors 1 pace = true ∧
    seed (seqP 1) 10 (growth^80/pace^70) pace = true ∧
    seed cp 4 (1/3) (3/2) = true ∧ seed up 6 (1/3) (3/2) = true ∧
    seed (opP 4 up) 5 0 (3/2) = true ∧
    (∀ i < 3, okP (minus (cp (i+1)) [1/3]) = true) ∧
    (∀ i < 3, okP (minus (up (i+3)) [1/3]) = true) ∧
    duel 1 2 = true ∧ duel 1 3 = true ∧ duel 5 1 = true := by native_decide

lemma factors_ok {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) {j : ℕ} {r : ℚ}
    (h : factors j r = true) : ∀ i, i < 6 → 0 < factor (recs q j) r i := by
  simp only [factors,List.all_eq_true,List.mem_range] at h
  intro i hi;rw [← factor_eval]; exact ok hq hu (h i hi)

lemma seeds_ok {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80)
    {f : ℕ → P} {g : Seq} {s : ℕ} {c r : ℚ} (e : ∀ k, ev q (f k) = g k)
    (h : seed f s c r = true) : Seeds g s c r := by
  simp only [seed,Bool.and_eq_true,List.all_eq_true,List.mem_range] at h
  refine ⟨?_,fun k hk => ?_⟩
  · simpa only [ev_minus,ev_const,e,sub_pos] using ok hq hu h.1
  · simpa only [ev_minus,ev_scale,e,sub_pos] using ok hq hu (h.2 k hk)

lemma win {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) {a b : ℕ}
    (ha : 1 ≤ a) (ha' : a < 6) (hb : 1 ≤ b) (hb' : b < 6)
    (hd : duel a b = true) {n : ℕ} (hn : 80 ≤ n) : terms q b n < terms q a n := by
  rw [duel,Bool.and_eq_true] at hd
  have h (i : ℕ) : ev q (opP b (seqP a) i) = forcing q a b i := by
    simp only [eval_op,seq_eval,forcing]
  have e (i : ℕ) : ev q (dp a b i) = delta q a b i := by
    rw [dp,ev_minus,seq_eval,seq_eval,delta]
  have hf := cone (by norm_num) (by norm_num) (factors_ok hq hu (checks.1 a ha' ha))
    (seeds_ok hq hu h hd.1) (fun k _ => (forcing_rec q a b k).ge)
  have g := cone (by norm_num) (by norm_num) (factors_ok hq hu (checks.1 b hb' hb))
    (seeds_ok hq hu e hd.2) (fun k hk => (hf k (by unfold since at hk;split at hk <;> omega)).1.le.trans
      (delta_rec q a b k).ge) n (by unfold since;split <;> omega)
  exact sub_pos.mp g.1

lemma y_growth {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) {n : ℕ} (hn : 80 ≤ n) :
    growth^n < terms q 1 n := by
  have fp : 0 < pace := by norm_num [pace]
  have hp : 0 < growth := by norm_num [growth]
  have h := cone (by positivity) (by norm_num [pace]) (factors_ok hq hu checks.2.1)
    (seeds_ok hq hu (seq_eval q 1) checks.2.2.1) (fun k _ => (series_rec q 1 k).ge)
  have step (k : ℕ) : pace^k * (growth^80/pace^70) < terms q 1 (10+k) := by
    induction k with
    | zero => simpa only [pow_zero,one_mul,Nat.add_zero] using (h 10 le_rfl).1
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_lt_mul_of_pos_left ih fp).trans (h _ (by omega)).2
  induction n, hn using Nat.le_induction with
  | base =>
    have e : pace^70 * (growth^80/pace^70) = growth^80 := by field_simp
    exact e ▸ step 70
  | succ n hn ih =>
    rw [pow_succ']
    apply lt_trans _ (h n (by omega)).2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num [growth,pace] : growth ≤ pace)
      (pow_nonneg hp.le n)) (mul_lt_mul_of_pos_left ih fp)

lemma cu_bounds {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) :
    (∀ k, 1 ≤ k → 1/3 < cSeq q k) ∧ (∀ k, 3 ≤ k → 1/3 < uSeq q k) := by
  obtain ⟨cf,_,_,cs,us,fs,ec,eu,_⟩ := checks
  have hr := factors_ok hq hu (cf 4 (by decide) (by decide))
  have e (i : ℕ) : ev q (cp i) = cSeq q i := by rw [cp,ev_minus,seq_eval,seq_eval,cSeq]
  have f (i : ℕ) : ev q (opP 4 up i) = op (recs q 4) (uSeq q) i := by
    simp only [eval_op,eval_up]
  have hf := cone (by norm_num) (by norm_num) hr (seeds_ok hq hu f fs)
    (fun i _ => (u_rec q i).ge)
  constructor
  · intro k hk
    by_cases h : k < 4
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa only [ev_minus,ev_const,e,sub_pos] using ok hq hu (ec i (by omega))
    exact (cone (by norm_num) (by norm_num) hr (seeds_ok hq hu e cs)
      (fun i _ => (c_rec q i).ge) k (by omega)).1
  · intro k hk
    by_cases h : k < 6
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa only [ev_minus,ev_const,eval_up,sub_pos] using ok hq hu (eu i (by omega))
    exact (cone (by norm_num) (by norm_num) hr (seeds_ok hq hu (eval_up q) us)
      (fun i hi => (hf i (by omega)).1.le) k (by omega)).1


def NN (n : ℕ) (F : Series) := ∀ k, k ≤ n → 0 ≤ atQ k F

structure Strong (n : ℕ) (h : ℚ) (F : Series) : Prop where
  start : atQ 0 F = 1
  first : 0 < atQ 1 F
  second : 0 < atQ 2 F + h * atQ 1 F
  later : ∀ k, k+3 ≤ n → max 0 (-atQ 2 F) < atQ (k+3) F

theorem convolve {n : ℕ} {h : ℚ} {F : Series} {a : Seq}
    (hf : Strong n h F) (ha : h ≤ a 0) (hn : NN n (gen a)) (hu : ∀ i, i < n → a i ≤ 1) :
    ∀ k, k ≤ n → 0 < atQ k (F * gen a) := by
  intro k hk
  rw [conv]
  match k with
  | 0 => simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,hf.start,gen_zero];norm_num
  | 1 =>
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      hf.start,one_mul,gen_zero,mul_one]
    exact add_pos_of_nonneg_of_pos (hn 1 hk) hf.first
  | 2 =>
    rw [sum_range_succ',sum_range_succ',sum_range_succ',sum_range_zero,zero_add]
    change 0 < atQ 2 F * atQ 0 (gen a) + atQ 1 F * atQ 1 (gen a) + atQ 0 F * atQ 2 (gen a)
    rw [gen_zero,mul_one,hf.start,one_mul,g_one]
    linarith [hn 2 hk,hf.second,mul_le_mul_of_nonneg_left ha hf.first.le]
  | k+3 =>
    let m := max 0 (-atQ 2 F)
    have h0 : 0 ≤ m := le_max_left _ _
    have h2 : -m ≤ atQ 2 F := neg_le.mp (le_max_right _ _)
    have v : m * atQ (k+1) (gen a) <
        ∑ i ∈ range (k+1), atQ (i+3) F * atQ (k-i) (gen a) := by
      rw [gen_step,mul_sum]
      apply sum_lt_sum
      · intro i hi
        have hi' := mem_range.mp hi
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right h0 (hu i (by omega))).trans (hf.later i (by omega)).le)
          (hn _ (by omega))
      · refine ⟨k,mem_range.mpr (by omega),?_⟩
        rw [Nat.sub_self,gen_zero,mul_one,mul_one]
        exact lt_of_le_of_lt (mul_le_of_le_one_right h0 (hu k (by omega))) (hf.later k hk)
    rw [sum_range_succ',sum_range_succ',sum_range_succ']
    simp only [Nat.sub_zero,Nat.add_sub_add_right,hf.start,one_mul]
    change 0 < (∑ i ∈ range (k+1), atQ (i+3) F * atQ (k-i) (gen a)) +
      atQ 2 F * atQ (k+1) (gen a) + atQ 1 F * atQ (k+2) (gen a) + atQ (k+3) (gen a)
    linarith [mul_le_mul_of_nonneg_right h2 (hn (k+1) (by omega)),
      mul_nonneg hf.first.le (hn (k+2) (by omega)),hn _ hk]

lemma nn_mul {n : ℕ} {F G : Series} (hf : NN n F) (hg : NN n G) : NN n (F*G) := by
  intro k hk
  rw [conv]
  refine sum_nonneg fun i hi => ?_
  have := mem_range.mp hi
  exact mul_nonneg (hf _ (by omega)) (hg _ (by omega))

lemma nn_add {n : ℕ} {F G : Series} (hf : NN n F) (hg : NN n G) : NN n (F+G) := by
  intro k hk;rw [map_add];exact add_nonneg (hf _ hk) (hg _ hk)

lemma nn_ker {n : ℕ} {a b : Seq} (h : ∀ i, i < n → a i ≤ b i) : NN n (ker b-ker a) := by
  intro k hk
  rw [map_sub,ker,ker]
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [← pow_one (X:Series),coeff_mul_X_pow,coeff_mul_X_pow,coeff_mk,coeff_mk]
    exact sub_nonneg.mpr (h k hk)

lemma resolvent (a b : Seq) :
    gen b = gen a + (ker b-ker a)*gen a*gen b := by
  have ha := gen_id a
  have hb := gen_id b
  linear_combination gen a * hb - gen b * ha

lemma lift_nn {n : ℕ} {a b : Seq} (h : ∀ i, i < n → a i ≤ b i) (hl : NN n (gen a)) :
    NN n (gen b) := by
  have hp := nn_mul (nn_ker h) hl
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [resolvent a b,map_add,conv]
    apply add_nonneg (hl k hk)
    refine sum_nonneg fun i hi => ?_
    have hi' := mem_range.mp hi
    by_cases he : i = 0
    · subst i; simp [coeff_zero_eq_constantCoeff,ker]
    · exact mul_nonneg (hp i (by omega)) (ih _ (by omega) (by omega))

lemma lift_times {n : ℕ} {a b : Seq} {F : Series}
    (h : ∀ i, i < n → a i ≤ b i) (hl : NN n (gen a)) (hf : NN n (F * gen a)) :
    NN n (F * gen b) := by
  rw [resolvent a b,show F*(gen a+(ker b-ker a)*gen a*gen b) =
    F*gen a + (ker b-ker a)*(F*gen a)*gen b by ring]
  exact nn_add hf (nn_mul (nn_mul (nn_ker h) hf) (lift_nn h hl))

lemma lift_gap {n : ℕ} {a b : Seq} (h : ∀ i, i < n → a i ≤ b i)
    (hl : NN n (gen a)) (hf : NN n (gap 1 (gen a) * gen a)) :
    NN n (gap 1 (gen b) - gap 1 (gen a)) := by
  have eq : gap 1 (gen b) - gap 1 (gen a) =
      (ker b-ker a)*(gap 1 (gen a)*gen b) := by
    have he := resolvent a b
    unfold gap
    linear_combination (1-C ℚ ((1:ℚ)^2)*X^2) * he
  rw [eq]
  exact nn_mul (nn_ker h) (lift_times h hl hf)

lemma lift_pair {n : ℕ} {a b c : Seq} (h : ∀ i, i < n → a i ≤ b i)
    (g : ∀ i, i < n → a i ≤ c i) (hl : NN n (gen a))
    (hf : NN n (mask*gen a*gen a*gen a)) :
    NN n (mask*gen b*gen c - mask*gen a*gen a) := by
  have h1 := lift_times h hl hf
  have h2 := lift_times g hl hf
  have h3 := lift_times g hl (F:=mask*gen a*gen b)
    (by rw [mul_right_comm (mask*gen a)]; exact h1)
  have eq : mask*gen b*gen c - mask*gen a*gen a =
      (ker b-ker a)*(mask*gen a*gen b*gen c) + (ker c-ker a)*(mask*gen a*gen a*gen c) := by
    linear_combination mask * gen c * (resolvent a b) + mask * gen a * (resolvent a c)
  rw [eq]
  exact nn_add (nn_mul (nn_ker h) h3) (nn_mul (nn_ker g) h2)


lemma cg_start (a : Seq) :
    atQ 0 (gap 1 (gen a)) = 1 ∧ atQ 1 (gap 1 (gen a)) = a 0 ∧
      atQ 2 (gap 1 (gen a)) = atQ 2 (gen a) - 1 := by
  refine ⟨?_,?_,?_⟩
  · rw [gap,map_sub,coeff_C_mul,coeff_mul_X_pow',if_neg (by decide),gen_zero]; ring
  · rw [gap,map_sub,coeff_C_mul,coeff_mul_X_pow',if_neg (by decide),g_one]; ring
  · rw [gap_eq 1 _ 0,gen_zero];ring

lemma l_init (q : ℚ) :
    entry q 4 0 = 1-2*q ∧ atQ 1 (L q) = 1-2*q ∧ atQ 2 (L q) = 1-6*q+4*q^2 := by
  have e0 : entry q 4 0 = 1-2*q := by norm_num [entry,adjust,raw,dval,digit];ring
  have e1 : entry q 4 1 = -2*q := by norm_num [entry,adjust,raw,dval,digit];ring
  refine ⟨e0,(g_one _).trans e0,?_⟩
  rw [L,series,gen_step _ 1]
  norm_num [sum_range_succ,gen_zero,g_one,e0,e1]
  ring

lemma u_init (q : ℚ) :
    atQ 0 (U q) = 1 ∧ atQ 1 (U q) = 1-4*q ∧ atQ 2 (U q) = -12*q+12*q^2 := by
  obtain ⟨_,h1,h2⟩ := l_init q
  have h0 : atQ 0 (L q) = 1 := gen_zero _
  simp only [U,conv,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    show 2-1=1 by rfl,h0,h1,h2,mask,coeff_mk]
  norm_num [numer,dval]
  constructor <;> ring

lemma upper_entry (q : ℚ) (hq : 0 < q) (i : ℕ) : entry q 4 i ≤ 1 := by
  have h : 0 ≤ ((↑(i/2):ℚ)+1)*q := by positivity
  norm_num [entry,adjust,raw,digit,dval]
  split_ifs with e
  · rw [(show Even i from ⟨i/2,by omega⟩).neg_pow,one_pow];linarith
  · rw [(show Odd i from ⟨i/2,by omega⟩).neg_pow,one_pow];linarith

lemma l_nn {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) (n : ℕ) : NN n (L q) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [L,series,gen_zero]; norm_num
    | 1 => rw [(l_init q).2.1];linarith
    | 2 => rw [(l_init q).2.2];nlinarith [sq_nonneg q]
    | i+3 =>
      have h : 1/3 < atQ (i+3) (L q) - atQ (i+1) (L q) :=
        (cu_bounds hq hu).1 (i+1) (by omega)
      linarith [ih (i+1) (by omega) (by omega)]

lemma l_products {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/80) (n : ℕ) :
    NN n (gap 1 (L q) * L q) ∧ NN n (U q * L q) := by
  have h0 : 1/4 ≤ entry q 4 0 := by rw [(l_init q).1];linarith
  have aux (F : Series) (hf : Strong n (1/4) F) : NN n (F * L q) :=
    fun k hk => (convolve hf h0 (l_nn hq hu n) (fun i _ => upper_entry q hq i) k hk).le
  obtain ⟨c,u⟩ := cu_bounds hq hu
  constructor
  · apply aux
    obtain ⟨e0,e1,e2⟩ := cg_start (entry q 4)
    change atQ 1 (gap 1 (L q)) = _ at e1
    change atQ 2 (gap 1 (L q)) = atQ 2 (L q) - 1 at e2
    rw [(l_init q).1] at e1
    rw [(l_init q).2.2] at e2
    refine ⟨e0,by linarith,by nlinarith [sq_nonneg q],?_⟩
    intro k _
    rw [gap_eq _ _ (k+1),one_pow,one_mul]
    have h : 1/3 < atQ (k+3) (L q) - atQ (k+1) (L q) := c (k+1) (by omega)
    exact max_lt (by linarith) (by nlinarith [sq_nonneg q])
  · apply aux
    obtain ⟨e0,e1,e2⟩ := u_init q
    refine ⟨e0,by linarith,by nlinarith [sq_nonneg q],?_⟩
    intro k _
    have h : 1/3 < atQ (k+3) (U q) := u (k+3) (by omega)
    exact max_lt (by linarith) (by nlinarith [sq_nonneg q])

lemma strong_lift {q : ℚ} {n : ℕ} {a : Seq} (hn : 80 ≤ n) (hq : 0 < q) (hu : q ≤ 1/80)
    (h : ∀ i, i < n → entry q 4 i ≤ a i) : Strong n (1/4) (gap 1 (gen a)) := by
  have e := lift_gap h (l_nn hq hu _) (l_products hq hu _).1
  have e1 := (h 0 (by omega))
  rw [(l_init q).1] at e1
  obtain ⟨b0,b1,b2⟩ := cg_start a
  have e2 := e 2 (by omega)
  rw [map_sub,(cg_start (entry q 4)).2.2] at e2
  have g : atQ 2 (gap 1 (gen a)) ≥ -6*q+4*q^2 := by
    change 0 ≤ atQ 2 (gap 1 (gen a)) - (atQ 2 (L q) - 1) at e2
    rw [(l_init q).2.2] at e2; linarith
  refine ⟨b0,by linarith,?_,?_⟩
  · rw [b1]
    nlinarith [sq_nonneg q]
  · intro k hk
    have x := e (k+3) hk
    rw [map_sub,gap_eq 1 (gen (entry q 4)) (k+1),one_pow,one_mul] at x
    have u : 1/3 < atQ (k+3) (gen (entry q 4)) - atQ (k+1) (gen (entry q 4)) :=
      (cu_bounds hq hu).1 (k+1) (by omega)
    exact max_lt (by linarith) (by nlinarith [sq_nonneg q])


def ref (n i : ℕ) := gen (changed n i)

lemma xc_eq (n i : ℕ) : xc n i = atQ n (ref n i) := initial_spec _ _ _ le_rfl
lemma yc_eq (n : ℕ) : yc n = atQ n (gen (alt n 1)) := initial_spec _ _ _ le_rfl

lemma swap_diff {n i : ℕ} (hi : i+2 < n) (j : ℕ) :
    changed n i j = alt n 0 j + (if j=i then -qn n else if j=i+2 then qn n else 0) := by
  rw [alt,dn_zero,zig_zero,changed,code,code,change,Equiv.swap_apply_def]
  have t : (-1:ℚ)^i * ((alternating n i:ℚ) - alternating n (i+2)) = 1 := by
    by_cases h : i%2=0
    · have he : alternating n i = alternating n (i+2)+1 := by
        unfold alternating;split_ifs <;> omega
      rw [he,(show Even i from ⟨i/2,by omega⟩).neg_pow,one_pow]
      push_cast;ring
    · have he : alternating n (i+2) = alternating n i+1 := by
        unfold alternating;split_ifs <;> omega
      rw [he,(show Odd i from ⟨i/2,by omega⟩).neg_pow,one_pow]
      push_cast;ring
  split_ifs with e f
  · subst j;linear_combination -(qn n)*t
  · subst j;rw [pow_add];linear_combination (qn n)*t
  · ring

lemma kernel_change {n i : ℕ} (hi : i+2 < n) :
    ker (changed n i) = ker (alt n 0) - C ℚ (qn n) * (1-X^2) * X^(i+1) := by
  have h : PowerSeries.mk (changed n i) = PowerSeries.mk (alt n 0) -
      C ℚ (qn n) * (X^i-X^(i+2)) := by
    apply PowerSeries.ext
    intro j
    rw [coeff_mk,map_sub,coeff_mk,coeff_C_mul,map_sub,coeff_X_pow,coeff_X_pow,swap_diff hi]
    split_ifs <;> first | omega | ring
  rw [ker,ker,h,pow_add,pow_succ];ring

lemma change_low {n i : ℕ} (hn : 11 ≤ n) (hi : i+2 < n) :
    ∀ j, j < n → entry (qn n) 4 j ≤ changed n i j := by
  intro j hj
  rw [entry,if_neg (by decide : ¬ (4:ℕ) ≤ 3),adjust,if_pos rfl,swap_diff hi,
    alt_eq (by omega) (by decide) hj]
  split_ifs <;> linarith [qnpos n]

lemma initial_change {n : ℕ} (hn : 11 ≤ n) : xc n 0 = terms (qn n) 5 n := by
  rw [xc_eq,ref,terms,series]
  have e (i : ℕ) (hi : i < n) : changed n 0 i = entry (qn n) 5 i := by
    rw [swap_diff (by omega),alt_eq (by omega) (by decide) hi]
    simp [entry,adjust]
  suffices h : ∀ k ≤ n, atQ k (gen (changed n 0)) = atQ k (gen (entry (qn n) 5)) from h n le_rfl
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [gen_step,gen_step]
      exact dot_congr (fun i hi => e i (by omega)) (fun i hi => ih i (by omega) (by omega))

lemma one_gap {n i : ℕ} (hn : 11 ≤ n) (hi : i+2 < n) :
    loss n (n+1) (change n i) = atQ (n-1-i) (gap 1 (baseRow n * ref n i)) := by
  have he : baseRow n - ref n i =
      C ℚ (qn n) * (gap 1 (baseRow n * ref n i) * X^(i+1)) := by
    have h := resolvent (alt n 0) (changed n i)
    rw [kernel_change hi] at h
    unfold gap ref baseRow
    rw [one_pow,map_one]
    linear_combination -h
  rw [loss,← row_scaled,target_eq,winner_zero hn]
  change (atQ n (baseRow n) - atQ n (ref n i)) / qn n = _
  rw [← map_sub,he,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega),
    show n-(i+1) = n-1-i by omega,mul_comm,mul_div_cancel_right₀ _ (qnpos _).ne']

lemma q80 {n : ℕ} (hn : 80 ≤ n) : qn n ≤ 1/80 := by
  have h : (80:ℚ) ≤ n := by exact_mod_cast hn
  nlinarith [qscale n,qnpos n,mul_le_mul_of_nonneg_right h (qnpos n).le]

lemma adjacent {n i : ℕ} (hn : 80 ≤ n) (hi : i+3 < n) : xc n i < xc n (i+1) := by
  have hq := qnpos n
  have hu := q80 hn
  have e : ref n (i+1) - ref n i =
      C ℚ (qn n) * (mask * ref n i * ref n (i+1) * X^(i+1)) := by
    have h := resolvent (changed n i) (changed n (i+1))
    rw [kernel_change hi,kernel_change (by omega),pow_succ _ (i+1)] at h
    unfold ref
    rw [mask_form]
    linear_combination h
  have h := lift_pair (change_low (by omega) (by omega : i+2<n))
    (change_low (by omega) hi) (l_nn hq hu n) (l_products hq hu n).2 (n-(i+1)) (by omega)
  rw [map_sub] at h
  have hh : 1/3 < atQ (n-(i+1)) (U (qn n)) := (cu_bounds hq hu).2 _ (by omega)
  rw [xc_eq,xc_eq,← sub_pos,← map_sub,e,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega)]
  exact mul_pos hq ((lt_trans (by norm_num : (0:ℚ) < 1/3) hh).trans_le (sub_nonneg.mp h))


theorem uniform_quarter {a : Seq} {n : ℕ} (hn : 60 ≤ n) (ha : Inside n fullLo fullHi a) :
    Safe n (1/16) a ∨ |atQ n (gen a)| ≤ growth^n := by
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
    exact positive_ok (by omega) (by norm_num) pl hi hp
  · right
    refine small_ok pl pu hi ?_ hs (initial_growth ha)
    intro i
    by_cases h : i < n
    · exact (hi i h).1.trans (hi i h).2
    · rw [(tail i (by omega)).1,(tail i (by omega)).2,fullLo,fullHi]
      split <;> norm_num

def threshold (n : ℕ) : ℚ := if n < 80 then 6*qn n else 1/4

structure ClassBounds (n : ℕ) : Prop where
  small : fib (dn n 3) n < yc n
  below : atQ n (gen (alt n 2)) < yc n
  signs : ∀ j, 1 ≤ j → j ≤ 2 → ∀ a, Legal n (n+1-j) a →
    Safe n (qn n) (code (dn n j) (qn n) a) ∨
    |atQ n (gen (code (dn n j) (qn n) a))| < yc n
  zero : ∀ a, Legal n (n+1) a →
    Safe n (threshold n / 4) (code 1 (qn n) a) ∨ |atQ n (rowSeries n a)| < xc n 0
  strong : ∀ i, i+2 < n → Strong n (threshold n) (gap 1 (ref n i))
  increasing : ∀ i, i+3 < n → xc n i < xc n (i+1)
  cross : ∀ i, i+2 < n → if i+1 < boundary n then xc n i < yc n else yc n < xc n i

lemma steps {n : ℕ} (h : ∀ i, i+3 < n → xc n i < xc n (i+1)) {i j : ℕ}
    (he : i ≤ j) (hj : j+2 < n) : xc n i ≤ xc n j := by
  induction j, he using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h j hj).le

lemma class_finite {n : ℕ} (hn : 11 ≤ n) (ht : n < 80) : ClassBounds n := by
  have h := class_pass n ht hn
  simp only [classCheck, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,fib_tab] at h
  have box (j : ℕ) (hj : j ≤ 2) (a : ℕ → ℕ) (ha : Legal n (n+1-j) a) :
      Safe n (if j=0 then 3/2 * qn n else qn n) (code (dn n j) (qn n) a) ∨
      |atQ n (gen (code (dn n j) (qn n) a))| < (if j=0 then xc n 0 else yc n) := by
    have hc := h.1.2 j (by omega)
    unfold classBox at hc
    exact cover_sound (inside_box ha) hc (fun _ _ _ _ _ h e => finiteTest_ok (by omega) h e)
  have aux (i : ℕ) (hi : i+2 < n) :
      Strong n (threshold n) (gap 1 (ref n i)) ∧
      (i+3 < n → xc n i < xc n (i+1)) ∧
      (if i+1 < boundary n then xc n i < yc n else yc n < xc n i) := by
    have t := h.2 i (by omega)
    simp only [rowCheck,decide_eq_true_eq] at t
    let v := initial (changed n i) n
    change 0 < v 1 ∧ 0 < v 2 - 1 + 6*qn n*v 1 ∧
      (∀ k < n-2, max 0 (1-v 2) < v (k+3) - v (k+1)) ∧
      (i+3 < n → v n < xc n (i+1)) ∧
      (if i+1 < boundary n then v n < yc n else yc n < v n) at t
    have eq (k : ℕ) (hk : k ≤ n) : atQ k (ref n i) = v k :=
      (initial_spec _ _ _ hk).symm
    obtain ⟨e0,e1,e2⟩ := cg_start (changed n i)
    have first : atQ 1 (gap 1 (ref n i)) = v 1 :=
      e1.trans ((g_one _).symm.trans (eq 1 (by omega)))
    have second : atQ 2 (gap 1 (ref n i)) = v 2 - 1 :=
      e2.trans (congrArg (· - 1) (eq 2 (by omega)))
    refine ⟨⟨e0,first.symm ▸ t.1,?_,?_⟩,t.2.2.2⟩
    · rw [threshold,if_pos ht,first,second]; exact t.2.1
    · intro k hk
      rw [gap_eq _ _ (k+1),one_pow,one_mul,eq _ hk,eq _ (by omega),second,neg_sub]
      exact t.2.2.1 k (by omega)
  refine ⟨h.1.1.1,?_,?_,?_,fun i hi => (aux i hi).1,fun i hi => (aux i (by omega)).2.1 hi,
    fun i hi => (aux i hi).2.2⟩
  · rw [← initial_spec _ n _ le_rfl];exact h.1.1.2
  · intro j h0 hj a ha
    simpa only [if_neg (show j≠0 by omega)] using box j hj a ha
  · intro a ha
    have t := box 0 (by decide) a ha
    rw [dn_zero,if_pos rfl,if_pos rfl] at t
    rw [threshold,if_pos ht,show 6*qn n/4=3/2*qn n by ring]
    exact t

lemma class_large {n : ℕ} (hn : 80 ≤ n) : ClassBounds n := by
  have hq := qnpos n
  have hu := q80 hn
  have hy : yc n = terms (qn n) 1 n := by
    rw [yc_eq,terms_eq _ (by decide),model_eq (by omega) (by decide) n le_rfl]
  obtain ⟨_,_,_,_,_,_,_,_,d12,d13,d51⟩ := checks
  have hx : yc n < xc n 0 := by
    rw [hy,initial_change (by omega)]
    exact win hq hu (by decide) (by decide) (by decide) (by decide) d51 hn
  have hg := (y_growth hq hu hn).trans_eq hy.symm
  constructor
  · rw [hy,dn_eq (by omega),← model_three,← terms_eq _ (by decide)]
    exact win hq hu (by decide) (by decide) (by decide) (by decide) d13 hn
  · rw [hy,model_eq (by omega) (by decide) n le_rfl,← terms_eq _ (by decide : 2 ≤ 3)]
    exact win hq hu (by decide) (by decide) (by decide) (by decide) d12 hn
  · intro j _ _ a ha
    exact (uniform_ok (by omega) (code_inside ha)).imp_right (fun e => e.trans_lt hg)
  · intro a ha
    have t := uniform_quarter (by omega) (code_inside ha)
    rw [Nat.cast_add,Nat.cast_one,qscale] at t
    rw [threshold,if_neg (by omega), show (1:ℚ)/4/4=1/16 by norm_num]
    exact t.imp_right (fun e => (e.trans_lt hg).trans hx)
  · intro i hi
    rw [threshold,if_neg (by omega)]
    exact strong_lift hn hq hu (change_low (by omega) hi)
  · exact fun _ hi => adjacent hn hi
  · intro i hi
    have h : boundary n = 1 := by unfold boundary;split_ifs <;> omega
    rw [h,if_neg (by omega)]
    exact hx.trans_le (steps (fun _ e => adjacent hn e) (Nat.zero_le i) hi)

theorem all_classes {n : ℕ} (hn : 11 ≤ n) : ClassBounds n := by
  rcases lt_or_ge n 80 with ht|ht
  · exact class_finite hn ht
  · exact class_large ht


lemma order_ref {n i : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (hi : i+2 < n)
    (ha : Legal n (n+1) a) (hs : Safe n (threshold n / 4) (code 1 (qn n) a)) :
    Ordered (fun j : Fin n => weight n 1 (ref n i * rowSeries n a) j.val) := by
  let J := ref n i * rowSeries n a
  have h0 : threshold n ≤ code 1 (qn n) a 0 := by linarith [hs.first]
  have pos (k : ℕ) (hk : k ≤ n) : 0 < atQ k (gap 1 J) := by
    have e : gap 1 J = gap 1 (ref n i) * rowSeries n a := by unfold J gap;ring
    rw [e]
    exact convolve ((all_classes hn).strong i hi) h0 hs.nonneg (unit_code ha) k hk
  have step (k : ℕ) (hk : k+2 < n) : (1:ℚ)^2*atQ k J < atQ (k+2) J := by
    rw [← sub_pos,← gap_eq];exact pos (k+2) hk.le
  have hp (k : ℕ) (hk : k<n) : 0 < atQ k J := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 | 1 =>
        have e := pos _ hk.le
        rw [gap,map_sub,coeff_C_mul,coeff_mul_X_pow',if_neg (by decide),mul_zero,sub_zero] at e
        exact e
      | k+2 =>
        have h := step k hk
        rw [one_pow,one_mul] at h
        exact (ih k (by omega) (by omega)).trans h
  intro x y h
  rw [← zig_zero] at h
  exact zig_order (by norm_num : (0:ℚ)<1) hp step x y h

lemma changed_score {n i : ℕ} (w : Fin n → ℚ) (hi : i+2 < n) :
    let x : Fin n := ⟨i,by omega⟩
    let z : Fin n := ⟨i+2,hi⟩
    score w (alternating n) - score w (change n i) =
      (w x-w z)*((alternating n x : ℚ)-alternating n z) := by
  intro x z
  have h := swap_gain w (fun j => (alternating n j.val : ℚ)) x z
    (by intro e;have := congrArg Fin.val e;unfold x z at this;simp at this)
  have he (j : Fin n) : (Equiv.swap x z j).val = Equiv.swap i (i+2) j.val := by
    simp only [Equiv.swap_apply_def,x,z,Fin.ext_iff]
    split_ifs <;> rfl
  simp only [he] at h
  unfold score change
  linear_combination -h

lemma ref_score {n : ℕ} (hn : 11 ≤ n) (i : ℕ) (a : ℕ → ℕ) :
    let w := fun j : Fin n => weight n 1 (ref n i * rowSeries n a) j.val
    xc n i - atQ n (rowSeries n a) = (score w (change n i) - score w a) * qn n := by
  rw [xc_eq]
  cases n with
  | zero => omega
  | succ n => exact difference n 1 (qn (n+1)) a (change (n+1) i)

lemma legal_change {n i : ℕ} (hn : 11 ≤ n) (hi : i+2 < n) :
    Legal n (n+1) (change n i) ∧ FirstChange n (change n i) i := by
  have hc := (attained hn).1
  have he (j : ℕ) (hj : j < n) : Equiv.swap i (i+2) j < n := by
    rw [Equiv.swap_apply_def];split_ifs <;> omega
  refine ⟨⟨hc.bpos,hc.bmax,fun j hj => hc.pos _ (he j hj),
      fun j hj => hc.upper _ (he j hj),fun j hj => hc.skip _ (he j hj),?_⟩,?_,?_⟩
  · intro j k hj hk eq
    exact (Equiv.swap i (i+2)).injective (hc.inj _ _ (he _ hj) (he _ hk) eq)
  · intro j hj
    rw [change,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rw [change,Equiv.swap_apply_left]
    intro e
    have := hc.inj _ _ hi (by omega) e
    omega

lemma xc_value (n i : ℕ) : xc n i = qn n ^ n * value n (n+1) (change n i) := by
  rw [xc_eq];exact row_scaled _ _

lemma yc_value (n : ℕ) : yc n = qn n ^ n * value n n (zig n 1) := by
  rw [yc_eq,alt,dn,scaled,Nat.add_sub_cancel]

theorem unique_internal {n i : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (hi : i+2 < n)
    (ha : Legal n (n+1) a) (e : FirstChange n a i) :
    value n (n+1) a ≤ value n (n+1) (change n i) ∧
    (value n (n+1) a = value n (n+1) (change n i) ↔ ∀ j, j < n → a j = change n i j) := by
  have hq := qnpos n
  have hb := all_classes hn
  have key (hit : xc n i ≤ atQ n (rowSeries n a)) : ∀ j, j < n → a j = change n i j := by
    have hs : Safe n (threshold n/4) (code 1 (qn n) a) :=
      (hb.zero a ha).resolve_right (not_lt_of_ge (((steps hb.increasing (Nat.zero_le i) hi).trans
        hit).trans (le_abs_self _)))
    let w := fun j : Fin n => weight n 1 (ref n i * rowSeries n a) j.val
    let x : Fin n := ⟨i,by omega⟩
    let z : Fin n := ⟨i+2,hi⟩
    obtain ⟨hle,heq⟩ := nearest hn ha (order_ref hn hi ha hs) x z rfl e.1 e.2
    have sc : score w (change n i) ≤ score w a := by
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_left _ hq
      exact (ref_score hn i a).symm.trans_le (sub_nonpos.mpr hit)
    have le : score w (alternating n)-score w a ≤
        (w x-w z)*((alternating n x:ℚ)-alternating n z) :=
      (sub_le_sub_left sc _).trans_eq (changed_score w hi)
    intro j hj
    have t := heq (hle.antisymm le) (Equiv.swap x z ⟨j,hj⟩)
    rw [Equiv.swap_apply_self] at t
    have id : (Equiv.swap x z ⟨j,hj⟩).val = Equiv.swap i (i+2) j := by
      simp only [Equiv.swap_apply_def,x,z,Fin.mk.injEq]
      split_ifs <;> rfl
    rw [id] at t
    exact t
  rw [xc_value,row_scaled] at key
  have key' (h : value n (n+1) (change n i) ≤ value n (n+1) a) :=
    key (mul_le_mul_of_nonneg_left h (pow_pos hq n).le)
  have eq (h : ∀ j, j < n → a j = change n i j) :=
    matches_value (show Matches n (n+1) a (change n i) from ⟨rfl,h⟩)
  refine ⟨?_,fun h => key' h.ge,eq⟩
  exact le_of_not_gt (fun h => h.ne (eq (key' h.le)).symm)


theorem y_attained {n : ℕ} (hn : 11 ≤ n) :
    Legal n n (zig n 1) ∧ zig n 1 0 = n+1 ∧
    ∀ i, 0 < i → i < n → zig n 1 i = alternating n i := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using
      legal_zig (n:=n) (by omega) (by decide : 1 ≤ 2)
  · simp [zig]
  · intro i h _
    unfold zig alternating
    split_ifs <;> omega

theorem unique_external {n b : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n b a)
    (hne : b ≠ n+1) :
    value n b a ≤ value n n (zig n 1) ∧
    (value n b a = value n n (zig n 1) ↔ b = n ∧ ∀ i, i < n → a i = zig n 1 i) := by
  have hb := ha.bmax
  have h := all_classes hn
  by_cases he : b = n ∧ ∀ i, i < n → a i = zig n 1 i
  · have e : value n b a = value n n (zig n 1) := by
      rw [he.1]
      unfold value det
      congr 1
      ext i k
      simp only [ht,Matrix.of_apply,he.2 (k.val-i.val) (by omega)]
    exact ⟨e.le,iff_of_true e he⟩
  suffices lt : value n b a < value n n (zig n 1) from ⟨lt.le,iff_of_false lt.ne he⟩
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (qnpos n).le n)
  rw [← yc_value,← scaled]
  by_cases hs : b ≤ n+1-3
  · have hd := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hs) (qnpos n).le
    have hc := coarse (mul_nonneg (Nat.cast_nonneg b) (qnpos n).le) (bounded n b hb)
      n (code_unit ha)
    exact lt_of_le_of_lt (((le_abs_self _).trans hc).trans (fib_mono
      (mul_nonneg (Nat.cast_nonneg b) (qnpos n).le) hd n)) h.small
  obtain ⟨j,h0,hj,rfl⟩ : ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ b = n+1-j := ⟨n+1-b,by omega,by omega,by omega⟩
  rcases h.signs j h0 hj a ha with safe|small
  · have hu (i : ℕ) (hi : i < n) : code (dn n j) (qn n) a i ≤ 1 :=
      ((code_inside ha i hi).2).trans (by unfold fullHi;split <;> norm_num)
    by_cases eq : ∀ i, i < n → a i = zig n j i
    · have hj2 : j=2 := by
        by_contra h
        have e : j=1 := by omega
        subst j
        exact he ⟨by omega,eq⟩
      have hv : value n (n+1-j) a = value n (n+1-j) (zig n j) := by
        unfold value det
        congr 1
        ext i k
        simp only [ht,Matrix.of_apply,eq (k.val-i.val) (by omega)]
      rw [scaled,hv,← scaled,hj2]
      exact h.below
    · push_neg at eq
      apply lt_of_lt_of_le (strict_compare (by omega) hj rfl ha (qnpos n) (qsmall (by omega))
        (dpos (by omega) (by omega : j ≤ 3)) ((bounds (by omega : 10 ≤ n)).good j hj) safe hu eq)
      rcases show j=1 ∨ j=2 by omega with rfl|rfl
      · exact (yc_eq n).ge
      · exact h.below.le
  · exact (le_abs_self _).trans_lt small

theorem class_order {n i : ℕ} (hn : 11 ≤ n) (hi : i+2 < n) :
    (i+3 < n → value n (n+1) (change n i) < value n (n+1) (change n (i+1))) ∧
    (if i+1 < boundary n then value n (n+1) (change n i) < value n n (zig n 1)
      else value n n (zig n 1) < value n (n+1) (change n i)) := by
  have h := all_classes hn
  have hp := (pow_pos (qnpos n) n).le
  constructor
  · intro e
    have t := h.increasing i e
    rw [xc_value,xc_value] at t
    exact lt_of_mul_lt_mul_left t hp
  · have t := h.cross i hi
    rw [xc_value,yc_value] at t
    split at t
    · rw [if_pos (by assumption)];exact lt_of_mul_lt_mul_left t hp
    · rw [if_neg (by assumption)];exact lt_of_mul_lt_mul_left t hp

lemma last_move {n : ℕ} (hn : 11 ≤ n) :
    Legal n (n+1) (moved n t01) ∧ FirstChange n (moved n t01) (n-2) ∧
    loss n (n+1) (moved n t01) = gamma (qn n) := by
  have hc := (attained hn).1
  have h1 : moved n t01 (n-2) = alternating n (n-1) := by
    have h := moved_tail t01 (by omega : 4 ≤ n) 1
    exact h
  refine ⟨legal_moved hn (by omega) _,⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [moved,place];split
    · have h : 1 < back n i := by unfold back;omega
      rw [t01,Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff];omega)
        (by simp [Fin.ext_iff];omega)]
      congr 1;unfold back;simp;omega
    · rfl
  · rw [h1]
    intro e
    have := hc.inj _ _ (by omega : n-1 < n) (by omega) e
    omega
  · rw [tail_formula hn (by omega),(Cert.small_eval _).2.2.2.1]

lemma ends_swapped {n : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n)
    (ha : Legal n (n+1) a) (e : FirstChange n a (n-2)) :
    a (n-2) = alternating n (n-1) ∧ a (n-1) = alternating n (n-2) := by
  obtain ⟨p,hp⟩ := realize hn (by omega : 2 ≤ n) ha e.1
  have h0 := (hp.2 (back n 0) (by unfold back;omega)).trans (moved_tail p (by omega) 0)
  have h1 := (hp.2 (back n 1) (by unfold back;omega)).trans (moved_tail p (by omega) 1)
  have ne : (p 1).val ≠ 1 := by
    intro he;rw [he] at h1; exact e.2 h1
  have hn' : (p 0).val ≠ (p 1).val := fun h => (by decide : (0:Fin 2) ≠ 1) (p.injective (Fin.ext h))
  have v : (p 0).val = 1 ∧ (p 1).val = 0 := by omega
  rw [v.1] at h0
  rw [v.2] at h1
  exact ⟨h1,h0⟩

theorem unique_last {n : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n)
    (ha : Legal n (n+1) a) (e : FirstChange n a (n-2)) :
    Matches n (n+1) a (moved n t01) := by
  have t := last_move hn
  have e1 := ends_swapped hn ha e
  have e2 := ends_swapped hn t.1 t.2.1
  refine ⟨rfl,fun i hi => ?_⟩
  rcases show i<n-2 ∨ i=n-2 ∨ i=n-1 by omega with h|rfl|rfl
  · exact (e.1 i h).trans (t.2.1.1 i h).symm
  · exact e1.1.trans e2.1.symm
  · exact e1.2.trans e2.2.symm


lemma no_last_only {n : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n (n+1) a)
    (e : ∀ i, i < n-1 → a i = alternating n i) :
    ∀ i, i < n → a i = alternating n i := by
  obtain ⟨p,hp⟩ := realize hn (by omega : 1 ≤ n) ha e
  intro i hi
  by_cases h : i < n-1
  · exact e i h
  have hz : i = back n 0 := by unfold back;omega
  have t := moved_tail p (by omega : 1 ≤ n) (0 : Fin 1)
  rw [show p 0 = 0 from Subsingleton.elim _ _] at t
  rw [hp.2 _ hi,hz]
  exact t

/-- In the full parameter string, index 0 is b and index i+1 is row index i. -/
def Deviates (n b : ℕ) (a : ℕ → ℕ) : ℕ → Prop
  | 0 => b ≠ n+1
  | i+1 => b = n+1 ∧ FirstChange n a i

def bestB (n r : ℕ) := if r=0 then n else n+1

def bestRow (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => zig n 1
  | i+1 => if i+2 < n then change n i else moved n t01

theorem exhaustive {n b : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n b a)
    (ne : ¬ Matches n b a (alternating n)) :
    ∃! r : ℕ, r < n ∧ Deviates n b a r := by
  have ex : ∃ r, r < n ∧ Deviates n b a r := by
    by_cases he : b = n+1
    · subst b
      obtain ⟨i,hi,e⟩ := first_exists (show ¬ ∀ i, i < n-1 → a i = alternating n i from
        fun h => ne ⟨rfl,no_last_only hn ha h⟩)
      exact ⟨i+1,by omega,by rw [Deviates];exact ⟨rfl,e⟩⟩
    · exact ⟨0,by omega,he⟩
  obtain ⟨r,hr,er⟩ := ex
  refine ⟨r,⟨hr,er⟩,?_⟩
  intro s hs
  have es : Deviates n b a s := hs.2
  change Deviates n b a r at er
  cases r <;> cases s <;> simp only [Deviates] at er es
  · rfl
  · exact False.elim (er es.1)
  · exact False.elim (es er.1)
  · rename_i i j
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (er.2.2 (es.2.1 i h))
    · rw [h]
    · exact False.elim (es.2.2 (er.2.1 j h))

/-- Existence and uniqueness in every possible first-deviation class. -/
theorem unique_class {n r : ℕ} (hn : 11 ≤ n) (hr : r < n) :
    Legal n (bestB n r) (bestRow n r) ∧ Deviates n (bestB n r) (bestRow n r) r ∧
    ∀ b a, Legal n b a → Deviates n b a r →
      value n b a ≤ value n (bestB n r) (bestRow n r) ∧
      (value n b a = value n (bestB n r) (bestRow n r) ↔
        b = bestB n r ∧ ∀ i, i < n → a i = bestRow n r i) := by
  cases r with
  | zero =>
    simp only [bestB,bestRow,Deviates,if_true]
    exact ⟨(y_attained hn).1,by omega,fun _ _ ha he => unique_external hn ha he⟩
  | succ i =>
    simp only [bestB,bestRow,Deviates,if_neg (Nat.succ_ne_zero i)]
    by_cases hi : i+2 < n
    · rw [if_pos hi]
      have e := legal_change hn hi
      refine ⟨e.1,⟨trivial,e.2⟩,?_⟩
      rintro _ a ha ⟨rfl,h⟩
      simpa only [true_and] using unique_internal hn hi ha h
    · rw [if_neg hi,show i = n-2 by omega]
      have e := last_move hn
      refine ⟨e.1,⟨trivial,e.2.1⟩,?_⟩
      rintro _ a ha ⟨rfl,h⟩
      have hm := unique_last hn ha h
      have eq := matches_value hm
      exact ⟨eq.le,iff_of_true eq hm⟩

lemma gap_short {n k : ℕ} (hn : 11 ≤ n) (hk : 2 ≤ k) (hs : 2*k < n) :
    loss n (n+1) (change n (n-1-k)) =
      squareCoeff (qn n) k - squareCoeff (qn n) (k-2) := by
  have h := (legal_change hn (by omega : n-1-k+2 < n)).2.1
  rw [one_gap hn (by omega),show n-1-(n-1-k)=k by omega]
  change atQ k (gap 1 (baseRow n * rowSeries n (change n (n-1-k)))) = _
  have e := gap_eq 1 (baseRow n * rowSeries n (change n (n-1-k))) (k-2)
  rw [Nat.sub_add_cancel hk,one_pow,one_mul,mixed_eq h (by omega : k ≤ n-1-k),
    mixed_eq h (by omega : k-2 ≤ n-1-k),square_model hn (by omega),square_model hn (by omega)] at e
  exact e

/-- The sharp cutoff for an arbitrary suffix of k entries. -/
theorem sharp_window {n b k : ℕ} {a : ℕ → ℕ}
    (hn : 29 ≤ n) (hk : 2 ≤ k) (hs : 2*k < n) (ha : Legal n b a)
    (hit : loss n b a < squareCoeff (qn n) k - squareCoeff (qn n) (k-2)) :
    b = n+1 ∧ ∀ i, i < n-k → a i = alternating n i := by
  have h : 11 ≤ n := by omega
  have hi : n-1-k+2 < n := by omega
  rw [← gap_short h hk hs] at hit
  have ht : value n (n+1) (change n (n-1-k)) < value n b a := by
    rw [loss_identity h,loss_identity h b]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hit (by positivity)) _
  by_cases he : b = n+1
  · subst b
    refine ⟨rfl,?_⟩
    by_contra ne
    obtain ⟨i,hii,e⟩ := first_exists ne
    have hv := (unique_internal h (by omega) ha e).1
    have le := steps (all_classes h).increasing (by omega : i ≤ n-1-k) hi
    rw [xc_value,xc_value] at le
    exact not_le_of_gt (ht.trans_le hv) (le_of_mul_le_mul_left le (pow_pos (qnpos n) n))
  · have below := (unique_external h ha he).1
    have cross := (class_order h hi).2
    have hb : boundary n = 1 := by unfold boundary;split_ifs <;> omega
    rw [hb,if_neg (by omega)] at cross
    exact False.elim ((ht.trans_le below).asymm cross)

#print axioms exhaustive
#print axioms unique_class
#print axioms class_order
#print axioms sharp_window

end Classes

namespace Stable

lemma rational_test {n k : ℕ} (p : ZP) (hd : p.natDegree ≤ k) :
    ∃ z : ℤ, ((n:ℚ)+1)^k * eval (qn n) p = (z:ℚ) ∧
      (↑(n+1):ℤ) ∣ z - p.coeff k := by
  induction k generalizing p with
  | zero =>
    refine ⟨p.coeff 0,?_,by simp⟩
    rw [pow_zero,one_mul]
    exact (congrArg (eval (qn n)) (Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hd))).trans (eval_C _ _)
  | succ k ih =>
    obtain ⟨z,hz,d⟩ := ih p.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one];omega)
    refine ⟨z+(↑(n+1):ℤ)^(k+1)*p.coeff 0,?_,?_⟩
    · have e := congrArg (eval (qn n)) (Polynomial.divX_mul_X_add p)
      rw [map_add,map_mul,eval_X,eval_C] at e
      rw [← e]
      push_cast
      rw [← hz,pow_succ]
      linear_combination ((n:ℚ)+1)^k * eval (qn n) p.divX * qscale n
    · rw [Polynomial.coeff_divX] at d
      rw [add_sub_right_comm,pow_succ]
      exact dvd_add d (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

lemma offset_bound {m : ℕ} (i j : Fin m) :
    (offset i.val-offset j.val).natAbs < m := by
  have e (k : ℕ) : (-1:ℤ)^k = if k%2=0 then 1 else -1 := by
    split
    · rw [(show Even k from ⟨k/2,by omega⟩).neg_pow,one_pow]
    · rw [(show Odd k from ⟨k/2,by omega⟩).neg_pow,one_pow]
  rw [offset,offset,e,e]
  split_ifs <;> simp only [neg_mul,one_mul] <;> omega

lemma degree_bound {m : ℕ} {p r : Moves m} (s : Fin m) (he : ∀ i, s < i → p i = r i) :
    (lossPoly p - lossPoly r).natDegree ≤ s.val := by
  rw [lossPoly,lossPoly,← sum_sub_distrib]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  rcases le_or_gt i s with h|h
  · apply (Polynomial.natDegree_sub_le _ _).trans
    exact max_le ((Polynomial.natDegree_C_mul_le _ _).trans ((square_lead i.val).1.trans h))
      ((Polynomial.natDegree_C_mul_le _ _).trans ((square_lead i.val).1.trans h))
  · rw [he i h,sub_self];simp

/-- Distinct suffix permutations remain distinct at this particular order. -/
theorem no_ties {m n : ℕ} (hn : 11 ≤ n) (hm : 2*m ≤ n+1)
    (h : m*(m-1) < n+1 ∨ Nat.Prime (n+1)) :
    Function.Injective (fun p : Moves m => value n (n+1) (moved n p)) := by
  classical
  intro p r eq
  dsimp only at eq
  have hp : eval (qn n) (lossPoly p - lossPoly r) = 0 := by
    rw [map_sub,poly_eval,poly_eval,← tail_formula hn hm,← tail_formula hn hm,
      loss,loss,eq,sub_self]
  apply Classical.byContradiction
  intro ne
  have hx : ∃ i, p i ≠ r i := by
    by_contra! he
    exact ne (Equiv.ext he)
  obtain ⟨i,hi⟩ := hx
  let a := univ.filter (fun i => p i ≠ r i)
  have ha : a.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let s := a.max' ha
  have hs : p s ≠ r s := (mem_filter.mp (max'_mem a ha)).2
  have he (i) (hi : s < i) : p i = r i := by
    by_contra hn
    exact not_le_of_gt hi (le_max' a i (mem_filter.mpr ⟨mem_univ _,hn⟩))
  obtain ⟨z,hz,d⟩ := rational_test (n:=n) _ (degree_bound s he)
  rw [hp,mul_zero] at hz
  have hez : z = 0 := by exact_mod_cast hz.symm
  rw [hez,zero_sub,dvd_neg,leading_difference s he,← Int.natAbs_dvd_natAbs,
    Int.natAbs_mul,Int.natAbs_natCast,← Nat.cast_add_one,Int.natAbs_natCast] at d
  have lt := offset_bound (r s) (p s)
  have pos : 0 < (offset (r s).val-offset (p s).val).natAbs := by
    rw [Int.natAbs_pos,sub_ne_zero]
    exact offset_inj.ne (fun e => hs (Fin.ext e.symm))
  rcases h with h|h
  · exact not_le_of_gt h ((Nat.le_of_dvd (Nat.mul_pos (by omega) pos) d).trans
      (Nat.mul_le_mul (by omega) (by omega)))
  · rcases h.dvd_mul.mp d with h|h
    · have := Nat.le_of_dvd (by omega) h;omega
    · have := Nat.le_of_dvd pos h;omega

#print axioms no_ties

end Stable
end A403325
end
