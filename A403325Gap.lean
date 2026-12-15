import A403325
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A403325 — strict extremal ranks for signed Hessenberg–Toeplitz determinants

Hudi He. Developed with OpenAI Codex. Lean 4.19.0 and Mathlib v4.19.0.
Compile A403325.lean to A403325.olean first and include its directory in LEAN_PATH.

All statements use the original Legal and value. Row indices start at zero.
runner_attained and unique_second give the exact second value and the only row
attaining it. five_in_order proves strict order and exhaustiveness of the top five.
tail_formula applies to arbitrary permutations supported on a short suffix.
stable_ranks proves eventual uniqueness and a fixed integer polynomial for
each of the first j places, for arbitrary j. Stable.leading_difference
identifies the highest differing coefficient for two suffix permutations.
The finite certificates use native_decide and hence Lean.ofReduceBool.
-/

noncomputable section
namespace A403325
open PowerSeries Finset

def alpha (q : ℚ) := 2 - 8*q + 3*q^2
def beta (q : ℚ) := 4 - 20*q + 18*q^2 - 4*q^3
def gamma (q : ℚ) := 3 - 2*q
def cutoff (q : ℚ) := alpha q + beta q
def fifthTarget (n : ℕ) := target n - qn n * cutoff (qn n)

def gapTest (n j : ℕ) (t : ℚ) : Bool :=
  cover (finiteTest n (qn n) t) 55 1
    (readSeq ((List.range (n+1)).map (botSeq n j)))
    (readSeq ((List.range (n+1)).map (topSeq n j)))

def gapOrders (n : ℕ) : Bool :=
  let t := fifthTarget n
  decide (fibTab (dn n 3) n < t) &&
    (List.range 3).all (fun j =>
      (j == 0 || decide (initial (alt n j) n n < t)) && gapTest n j t)

theorem gapCert : ∀ n < 60, 11 ≤ n → gapOrders n = true := by native_decide

lemma q_upper {n : ℕ} (hn : 11 ≤ n) : qn n ≤ 1/12 := by
  have h : (11:ℚ) ≤ n := by exact_mod_cast hn
  nlinarith [qscale n,qnpos n,mul_le_mul_of_nonneg_right h (qnpos n).le]

lemma q_large {n : ℕ} (hn : 60 ≤ n) : qn n ≤ 1/60 := by
  have h : (60:ℚ) ≤ n := by exact_mod_cast hn
  nlinarith [qscale n,qnpos n,mul_le_mul_of_nonneg_right h (qnpos n).le]

lemma cutoff_le {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/12) : cutoff q ≤ 6 := by
  unfold cutoff alpha beta
  nlinarith [mul_le_mul_of_nonneg_right hu hq.le, pow_pos hq 3]

open Cert in
lemma diff_lower {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) {j : ℕ} (h0 : 1 ≤ j)
    (hj : j ≤ 3) {k : ℕ} (hk : 8 ≤ k) :
    6*q < diff q j k ∧ (3/2)*diff q j k < diff q j (k+1) := by
  have v := valid_at hq hu
  have hf := cone (by norm_num) (by norm_num) (v.factors 0 (by decide))
    (v.forceSeed j h0 hj) (fun i _ => (force_rec q j i).ge)
  have cert : ∀ j < 4, 1 ≤ j → positive (minus (diffP j 8) (scale 6 [0,1])) = true := by
    native_decide
  have h : 6*q < diff q j 8 := by
    simpa only [ev_minus,eval_diff,ev_scale,ev_var,sub_pos] using valid hq hu (cert j (by omega) h0)
  exact cone (by positivity) (by norm_num) (v.factors j hj)
    ⟨h,(v.diffSeed j h0 hj).2⟩
    (fun i _ => (hf i (by omega)).1.le.trans (diff_rec q hj i).ge) k hk

open Cert in
lemma beats_extra {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) (n : ℕ) (hn : 60 ≤ n) :
    growth^n + 1 < model q 0 n := by
  have v := valid_at hq hu
  have fp : 0 < fast := by norm_num [fast]
  let s := (growth^60+1)/fast^50
  have cert : positive (minus (pol 0 10) [(growth^60+1)/fast^50]) = true := by native_decide
  have h (k : ℕ) : fast^k * s < model q 0 (10+k) := by
    induction k with
    | zero => simpa only [pow_zero,one_mul,Nat.add_zero,s,ev_minus,ev_const,eval_pol,sub_pos]
        using valid hq hu cert
    | succ k ih =>
      rw [pow_succ',mul_assoc,Nat.add_succ]
      exact (mul_lt_mul_of_pos_left ih fp).trans (model_fast hu v _ (by omega))
  induction n, hn using Nat.le_induction with
  | base =>
    have e : fast^50 * s = growth^60 + 1 := by unfold s; field_simp
    exact e ▸ h 50
  | succ n hn ih =>
    rw [pow_succ']
    apply lt_trans _ (model_fast hu v n (by omega))
    have hp : 0 ≤ growth^n := pow_nonneg (by norm_num [growth]) n
    unfold growth fast at *
    linarith

structure Exclusion (n : ℕ) (t : ℚ) : Prop where
  small : fib (dn n 3) n < t
  compare : ∀ j, 1 ≤ j → j ≤ 2 → atQ n (gen (alt n j)) < t
  signs : ∀ j, j ≤ 2 → ∀ a, Legal n (n+1-j) a →
    Safe n (qn n) (code (dn n j) (qn n) a) ∨
    |atQ n (gen (code (dn n j) (qn n) a))| < t

theorem fifth_exclusion {n : ℕ} (hn : 11 ≤ n) : Exclusion n (fifthTarget n) := by
  rcases lt_or_ge n 60 with ht|ht
  · have cert := gapCert n ht hn
    simp only [gapOrders,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
      fib_tab,Bool.or_eq_true,beq_iff_eq] at cert
    refine ⟨cert.1,?_,?_⟩
    · intro j h0 hj
      rw [← initial_spec _ n _ le_rfl]
      exact (cert.2 j (by omega)).1.resolve_left (by omega)
    · intro j hj a ha
      have hc := (cert.2 j (by omega)).2
      unfold gapTest at hc
      exact cover_sound (inside_box ha) hc (fun _ _ _ _ _ h e => finiteTest_ok (by omega) h e)
  have hq := qnpos n
  have hu := q_large ht
  have h := mul_le_mul_of_nonneg_left (cutoff_le hq (q_upper hn)) hq.le
  rw [fifthTarget,target_model hn]
  have low (j : ℕ) (h0 : 1 ≤ j) (hj : j ≤ 3) :
      model (qn n) j n < model (qn n) 0 n - qn n * cutoff (qn n) := by
    have g := (diff_lower hq hu h0 hj (show 8 ≤ n by omega)).1
    unfold diff at g
    linarith
  constructor
  · rw [dn_eq (by omega),← model_three]; exact low 3 (by decide) (by decide)
  · intro j h0 hj
    rw [model_eq (by omega) hj n le_rfl]
    exact low j h0 (by omega)
  · intro j _ a ha
    rcases uniform_ok ht (code_inside ha) with hs|hs
    · exact Or.inl hs
    · exact Or.inr (lt_of_le_of_lt hs (by linarith [beats_extra hq hu n ht]))

lemma dn_zero (n : ℕ) : dn n 0 = 1 := by simp [dn,qscale]

lemma qualify {n b : ℕ} {a : ℕ → ℕ} {t : ℚ} (hn : 11 ≤ n) (he : Exclusion n t)
    (ha : Legal n b a) (hit : t ≤ qn n ^ n * value n b a) :
    b = n+1 ∧ Safe n (qn n) (code 1 (qn n) a) := by
  rw [← scaled] at hit
  have hb := ha.bmax
  by_cases hs : b ≤ n+1-3
  · have hd := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hs) (qnpos n).le
    have hc := coarse (mul_nonneg (Nat.cast_nonneg b) (qnpos n).le) (bounded n b hb)
      n (code_unit ha)
    exact False.elim ((not_lt_of_ge hit) (lt_of_le_of_lt (((le_abs_self _).trans hc).trans
      (fib_mono (mul_nonneg (Nat.cast_nonneg b) (qnpos n).le) hd n)) he.small))
  obtain ⟨j,hj,rfl⟩ : ∃ j, j ≤ 2 ∧ b = n+1-j := ⟨n+1-b, by omega, by omega⟩
  rcases he.signs j hj a ha with safe|small
  · by_cases hz : j = 0
    · subst j; rw [dn_zero] at safe; exact ⟨rfl,safe⟩
    have hu (i : ℕ) (hi : i < n) : code (dn n j) (qn n) a i ≤ 1 :=
      ((code_inside ha i hi).2).trans (by unfold fullHi; split <;> norm_num)
    exfalso
    apply (not_lt_of_ge hit)
    apply lt_of_le_of_lt _ (he.compare j (by omega) hj)
    by_cases e : ∀ i, i < n → a i = zig n j i
    · have eq : value n (n+1-j) a = value n (n+1-j) (zig n j) := by
        unfold value det
        congr 1
        ext i k
        simp only [ht,Matrix.of_apply,e (k.val-i.val) (by omega)]
      unfold alt dn
      rw [scaled,scaled,eq]
    · push_neg at e
      exact (strict_compare (by omega) hj rfl ha (qnpos n) (qsmall (by omega))
        (dpos (by omega) (by omega : j ≤ 3)) ((bounds (by omega : 10 ≤ n)).good j hj) safe hu e).le
  · exact False.elim ((not_lt_of_ge hit) (lt_of_le_of_lt (le_abs_self _) small))

def baseRow (n : ℕ) := gen (alt n 0)
def rowSeries (n : ℕ) (a : ℕ → ℕ) := gen (code 1 (qn n) a)

lemma base_eq (n : ℕ) : baseRow n = rowSeries n (alternating n) := by
  rw [baseRow,alt,dn_zero,zig_zero,rowSeries]

lemma row_scaled (n : ℕ) (a : ℕ → ℕ) :
    atQ n (rowSeries n a) = qn n ^ n * value n (n+1) a := by
  have h := scaled n (n+1) a (qn n)
  rw [Nat.cast_add,Nat.cast_one,qscale] at h
  exact h

lemma base_good {n : ℕ} (hn : 11 ≤ n) : Good n (qn n) 1 (baseRow n) := by
  have h := (bounds (by omega : 10 ≤ n)).good 0 (by decide)
  rw [dn_zero] at h
  exact h

lemma unit_code {n : ℕ} {a : ℕ → ℕ} (ha : Legal n (n+1) a) (i : ℕ) (hi : i < n) :
    code 1 (qn n) a i ≤ 1 := by
  have h := (code_inside ha i hi).2
  rw [Nat.cast_add,Nat.cast_one,qscale] at h
  exact h.trans (by unfold fullHi; split <;> norm_num)

lemma same_prefix {n r : ℕ} {a : ℕ → ℕ}
    (e : ∀ i, i < r → a i = alternating n i) (k : ℕ) (hk : k ≤ r) :
    atQ k (rowSeries n a) = atQ k (baseRow n) := by
  rw [base_eq]
  unfold rowSeries
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [gen_step,gen_step]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [ih (k-i) (by omega) (by omega),code,code,e i (by omega)]

def partialBound (q : ℚ) (b : Seq) (k m : ℕ) :=
  ∑ i ∈ range m, (b (k-i) - b (k-i-2) - 3*q) * b i

lemma gap_lower {n k m : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n)
    (ha : Legal n (n+1) a) (hs : Safe n (qn n) (code 1 (qn n) a))
    (hk : k+3 < n) (hm : m ≤ k+1)
    (e : ∀ i, i < m → atQ i (rowSeries n a) = atQ i (baseRow n)) :
    partialBound (qn n) (fun i => atQ i (baseRow n)) (k+3) m ≤
      atQ (k+3) (gap 1 (baseRow n * rowSeries n a)) := by
  let q := qn n
  let B := baseRow n
  let G := rowSeries n a
  let C := gap 1 B
  have hq : 0 < q := qnpos n
  have hb : Good n q 1 B := base_good hn
  have h0 : atQ 0 C = 1 := by
    rw [show C = gap 1 B from rfl,gap,map_sub,coeff_C_mul,coeff_mul_X_pow',
      if_neg (by decide),hb.start]; ring
  have h1 : 0 ≤ atQ 1 C := by
    rw [show C = gap 1 B from rfl,gap,map_sub,coeff_C_mul,coeff_mul_X_pow',
      if_neg (by decide),mul_zero,sub_zero]
    exact le_trans (by unfold q; linarith [q_upper hn]) hb.first
  have h2 : -3*q ≤ atQ 2 C := by
    rw [show C = gap 1 B from rfl,gap_eq 1 B 0,hb.start,mul_one]
    exact hb.second
  have np (i : ℕ) (hi : i ≤ n) : 0 ≤ atQ i G := hs.nonneg i hi
  have hsum : partialBound q (fun i => atQ i B) (k+3) m ≤
      ∑ i ∈ range (k+1), (atQ (i+3) C - 3*q)*atQ (k-i) G := by
    rw [← sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono hm) ?_)
    · apply le_of_eq
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [show k-(k-i)=i by omega, show atQ i G = atQ i B from e i hi',
        show C = gap 1 B from rfl,gap_eq 1 B (k-i+1), one_pow,one_mul,
        show k-i+1+2=k+3-i by omega,show k-i+1=k+3-i-2 by omega]
    · intro i hi _
      have hi' := mem_range.mp hi
      apply mul_nonneg _ (np _ (by omega))
      rw [show C = gap 1 B from rfl,gap_eq 1 B (k-i+1)]
      exact sub_nonneg.mpr (hb.later _ (by omega)).le
  have hh : 3*q*atQ (k+1) G ≤ ∑ i ∈ range (k+1), 3*q*atQ (k-i) G := by
    unfold G rowSeries
    rw [gen_step,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (unit_code ha i (by omega))) (np _ (by omega))
  simp only [sub_mul,sum_sub_distrib] at hsum
  have he : gap 1 (B*G) = C*G := by unfold C gap; ring
  change partialBound q (fun i => atQ i B) (k+3) m ≤ atQ (k+3) (gap 1 (B*G))
  rw [he,conv,sum_range_succ',sum_range_succ',sum_range_succ']
  simp only [Nat.add_sub_add_right,Nat.sub_zero,h0,one_mul]
  have u := mul_nonneg h1 (np (k+2) (by omega))
  have v := mul_le_mul_of_nonneg_right h2 (np (k+1) (by omega))
  change _ ≤ (∑ i ∈ range (k+1), atQ (i+3) C * atQ (k-i) G) +
    atQ 2 C * atQ (k+1) G + atQ 1 C * atQ (k+2) G + atQ (k+3) G
  linarith [np (k+3) (by omega)]

def width (k : ℕ) := if k=6 then 4 else if k=7 then 2 else 1

def localCheck (n : ℕ) : Bool :=
  let b := readSeq (table 1 (fun g => dot (alt n 0) g) n)
  decide (∀ k < n, 4 ≤ k → cutoff (qn n) <
    if k < 6 then dot b b k - dot b b (k-2)
    else partialBound (qn n) b k (width k))

theorem local_cert : ∀ n < 60, 11 ≤ n → localCheck n = true := by native_decide

lemma local_sep {n k : ℕ} (hn : 11 ≤ n) (ht : n < 60) (hk : 4 ≤ k) (hkn : k < n) :
    let b := fun i => atQ i (baseRow n)
    cutoff (qn n) < if k < 6 then dot b b k - dot b b (k-2)
      else partialBound (qn n) b k (width k) := by
  intro b
  have h := local_cert n ht hn
  simp only [localCheck,decide_eq_true_eq] at h
  let c := initial (alt n 0) n
  have he (i : ℕ) (hi : i ≤ n) : c i = b i := initial_spec _ _ _ hi
  have hd (i : ℕ) (hi : i ≤ n) : dot c c i = dot b b i :=
    dot_congr (fun _ hl => he _ (hl.trans hi)) (fun _ hl => he _ (hl.trans hi))
  have hl : cutoff (qn n) < if k < 6 then dot c c k - dot c c (k-2)
      else partialBound (qn n) c k (width k) := h k hkn hk
  have hp : partialBound (qn n) c k (width k) = partialBound (qn n) b k (width k) := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    unfold width at hi'
    split_ifs at hi' <;> rw [he _ (by omega),he _ (by omega),he _ (by omega)]
  rwa [hd k hkn.le,hd (k-2) (by omega),hp] at hl

open Cert in
lemma square_lower {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) {k : ℕ} (hk : 4 ≤ k) (hk' : k < 8) :
    6 < dot (model q 0) (model q 0) k - dot (model q 0) (model q 0) (k-2) := by
  have cert : ∀ k < 8, 4 ≤ k → positive (minus (minus (dotP (pol 0) (pol 0) k)
      (dotP (pol 0) (pol 0) (k-2))) [6]) = true := by native_decide
  simpa only [ev_minus,dotP_eval,eval_pol,ev_const,sub_pos] using valid hq hu (cert k hk' hk)

open Cert in
lemma cg_lower {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) {i : ℕ} (hi : 6 ≤ i) :
    61/10 < cg q 0 i ∧ 3/2 * cg q 0 i < cg q 0 (i+1) := by
  have cert : checkSeed (cgP 0) 6 (61/10) = true := by native_decide
  exact cone (by norm_num) (by norm_num) ((valid_at hq hu).factors 0 (by decide))
    (seed_ok hq hu (eval_cg q 0) cert) (fun k _ => (cg_rec _ (by decide : 0 ≤ 2) k).ge) i hi

lemma mixed_eq {n r k : ℕ} {a : ℕ → ℕ} (e : ∀ i, i < r → a i = alternating n i)
    (hk : k ≤ r) :
    atQ k (baseRow n * rowSeries n a) =
      dot (fun i => atQ i (baseRow n)) (fun i => atQ i (baseRow n)) k := by
  rw [conv]
  exact sum_congr rfl (fun i _ => by rw [same_prefix e _ (by omega)])

lemma square_model {n k : ℕ} (hn : 11 ≤ n) (hk : k ≤ n) :
    dot (fun i => atQ i (baseRow n)) (fun i => atQ i (baseRow n)) k =
      dot (model (qn n) 0) (model (qn n) 0) k :=
  dot_congr (fun i hi => model_eq (by omega) (by decide) i (by omega))
    (fun i hi => model_eq (by omega) (by decide) i (by omega))

lemma single_lower {n k : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n)
    (ha : Legal n (n+1) a) (hs : Safe n (qn n) (code 1 (qn n) a)) (hk : k+3 < n) :
    cg (qn n) 0 (k+1) - 3*qn n ≤ atQ (k+3) (gap 1 (baseRow n * rowSeries n a)) := by
  have h := gap_lower hn ha hs hk (show 1 ≤ k+1 by omega) (by
    intro i hi; have : i = 0 := by omega
    subst i; simp [baseRow,rowSeries])
  simp only [partialBound,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,
    show k+3-2=k+1 by omega,baseRow,gen_zero,mul_one] at h
  rw [model_eq (by omega) (by decide) _ (by omega),model_eq (by omega) (by decide) _ (by omega)] at h
  simpa [cg,dval] using h

theorem separated {n k : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n)
    (ha : Legal n (n+1) a) (hs : Safe n (qn n) (code 1 (qn n) a))
    (hk : 4 ≤ k) (hkn : k < n) (e : ∀ i, i < n-1-k → a i = alternating n i) :
    cutoff (qn n) < atQ k (gap 1 (baseRow n * rowSeries n a)) := by
  have near (h : k ≤ n-1-k) :
      atQ k (gap 1 (baseRow n * rowSeries n a)) =
        let b := fun i => atQ i (baseRow n)
        dot b b k - dot b b (k-2) := by
    have eq := gap_eq 1 (baseRow n * rowSeries n a) (k-2)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ k),one_pow,one_mul,mixed_eq e h,
      mixed_eq e (by omega : k-2 ≤ n-1-k)] at eq
    exact eq
  rcases lt_or_ge n 60 with ht|ht
  · have t := local_sep hn ht hk hkn
    dsimp only at t
    split at t
    · rw [near (by omega)]; exact t
    · apply lt_of_lt_of_le t
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
      have hw : width k ≤ l+1 ∧ width k ≤ n-k := by unfold width; split_ifs <;> omega
      subst k
      exact gap_lower hn ha hs hkn hw.1 (fun _ hi => same_prefix e _ (by omega))
  have hu := q_large ht
  have hq := qnpos n
  apply lt_of_le_of_lt (cutoff_le hq (q_upper hn))
  by_cases h : k < 8
  · rw [near (by omega)]
    dsimp only
    rw [square_model hn hkn.le,square_model hn (by omega)]
    exact square_lower hq hu hk h
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k by omega)
  apply lt_of_lt_of_le _ (single_lower hn ha hs hkn)
  linarith [(cg_lower hq hu (show 6 ≤ l+1 by omega)).1]

def loss (n b : ℕ) (a : ℕ → ℕ) :=
  (target n - qn n ^ n * value n b a) / qn n

def score {n : ℕ} (w : Fin n → ℚ) (a : ℕ → ℕ) := ∑ i : Fin n, w i * (a i.val : ℚ)

lemma loss_score {n : ℕ} (hn : 11 ≤ n) (a : ℕ → ℕ) :
    let w := fun i : Fin n => weight n 1 (baseRow n * rowSeries n a) i.val
    loss n (n+1) a = score w (alternating n) - score w a := by
  intro w
  rw [loss,← row_scaled,target_eq,winner_zero hn]
  change (atQ n (baseRow n) - _) / _ = _
  apply (div_eq_iff (qnpos n).ne').mpr
  unfold w
  rw [base_eq]
  cases n with
  | zero => omega
  | succ n => exact difference n 1 (qn (n+1)) a (alternating (n+1))

lemma swap_gain {n : ℕ} (w a : Fin n → ℚ) (x y : Fin n) (h : x ≠ y) :
    (∑ i, w i * a (Equiv.swap x y i)) - (∑ i, w i * a i) =
      (w x-w y)*(a y-a x) := by
  rw [← sum_sub_distrib, sum_eq_add_sum_diff_singleton (mem_univ x),
    sum_eq_add_sum_diff_singleton (show y ∈ univ \ {x} by simp [Ne.symm h])]
  rw [sum_eq_zero (by
    intro i hi
    simp only [mem_sdiff, mem_singleton,mem_univ,true_and] at hi
    rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2,sub_self]),
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

def Ordered {n : ℕ} (w : Fin n → ℚ) :=
  ∀ x y : Fin n, alternating n x < alternating n y → w x < w y

lemma repair {n : ℕ} {w : Fin n → ℚ} {a : ℕ → ℕ}
    (hn : 11 ≤ n) (ha : Legal n (n+1) a) (ho : Ordered w)
    (x y : Fin n) (hxy : x ≠ y) :
    (w x-w y)*((a y : ℚ)-a x) ≤ score w (alternating n) - score w a ∧
    ((w x-w y)*((a y : ℚ)-a x) = score w (alternating n) - score w a →
      ∀ i : Fin n, a (Equiv.swap x y i).val = alternating n i) := by
  have hz := (attained hn).1
  obtain ⟨σ,hσ⟩ := ha.perm hz
  let c (i : Fin n) : ℚ := alternating n i.val
  let τ := (Equiv.swap x y).trans σ
  have h (i j) (e : c i < c j) : w i < w j := ho i j (Nat.cast_lt.mp e)
  have hi : Function.Injective c := fun i j eq =>
    Fin.ext (hz.inj _ _ i.isLt j.isLt (Nat.cast_injective eq))
  have gain := swap_gain w (fun i => (a i.val : ℚ)) x y hxy
  have e : ∑ i, w i * (a (Equiv.swap x y i).val : ℚ) = ∑ i, w i * c (τ i) := by
    exact sum_congr rfl (fun i _ => by rw [hσ]; rfl)
  rw [e] at gain
  have mono : Monovary w c := fun i j e => (h i j e).le
  have le : ∑ i, w i * c (τ i) ≤ ∑ i, w i * c i := mono.sum_mul_comp_perm_le_sum_mul
  change _ = (w x-w y)*((a y : ℚ)-a x) at gain
  rw [← gain]
  change _ ≤ (∑ i, w i * c i) - _ ∧ (_ = (∑ i, w i * c i) - _ → _)
  refine ⟨sub_le_sub_right le _,?_⟩
  intro eq i
  have he : τ i = i := by
    by_contra hne
    exact (strict_sum w c τ h hi ⟨i,hne⟩).ne (sub_left_inj.mp eq)
  rw [hσ]
  exact congrArg (fun j : Fin n => alternating n j.val) he

lemma next_digit {n : ℕ} {x z y : Fin n} (hz : z.val = x.val+2) (hy : x.val < y.val) :
    (alternating n z < alternating n x ∧ alternating n y ≤ alternating n z) ∨
    (alternating n x < alternating n z ∧ alternating n z ≤ alternating n y) := by
  unfold alternating
  split_ifs <;> omega

lemma nearest {n : ℕ} {w : Fin n → ℚ} {a : ℕ → ℕ}
    (hn : 11 ≤ n) (ha : Legal n (n+1) a) (ho : Ordered w)
    (x z : Fin n) (hz : z.val = x.val+2)
    (e : ∀ i, i < x.val → a i = alternating n i) (ne : a x ≠ alternating n x) :
    (w x-w z)*((alternating n x : ℚ)-alternating n z) ≤ score w (alternating n) - score w a ∧
    ((w x-w z)*((alternating n x : ℚ)-alternating n z) = score w (alternating n) - score w a →
      ∀ i : Fin n, a (Equiv.swap x z i).val = alternating n i) := by
  have hc := (attained hn).1
  obtain ⟨σ,hσ⟩ := ha.perm hc
  let y := σ.symm x
  have ey : a y = alternating n x := by rw [hσ]; simp [y]
  have hy : x.val < y.val := by
    rcases lt_trichotomy y.val x.val with h|h|h
    · have eq := hc.inj _ _ y.isLt x.isLt ((e _ h).symm.trans ey)
      omega
    · exact False.elim (ne (h ▸ ey))
    · exact h
  have ht : x.val < (σ x).val := by
    rcases lt_trichotomy (σ x).val x.val with h|h|h
    · have eq := ha.inj _ _ (σ x).isLt x.isLt ((e _ h).trans (hσ x).symm)
      omega
    · exact False.elim (ne ((hσ x).trans (congrArg _ h)))
    · exact h
  obtain ⟨le,eq⟩ := repair hn ha ho x y (by intro h; rw [h] at hy; omega)
  have wm (i j : Fin n) (h : alternating n i.val ≤ alternating n j.val) : w i ≤ w j := by
    rcases h.eq_or_lt with he|hl
    · rw [show i = j from Fin.ext (hc.inj _ _ i.isLt j.isLt he)]
    · exact (ho _ _ hl).le
  have prod {u v a b : ℚ} (hu : u < v) (ha : a ≤ b) (hp : 0 < a) (hv : 0 ≤ v) :
      u*a < v*b :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hu hp) (mul_le_mul_of_nonneg_left ha hv)
  have strict : y ≠ z →
      (w x-w z)*((alternating n x : ℚ)-alternating n z) <
      (w x-w y)*((a y : ℚ)-a x) := by
    intro hne
    rw [ey,hσ x]
    have hny := fun h => hne (Fin.ext (hc.inj _ _ y.isLt z.isLt h))
    rcases next_digit hz hy with ⟨h,h'⟩|⟨h,h'⟩ <;>
      rcases next_digit hz ht with ⟨ht',ht''⟩|⟨ht',ht''⟩
    · exact prod (sub_lt_sub_left (ho _ _ (lt_of_le_of_ne h' hny)) _)
        (sub_le_sub_left (Nat.cast_le.mpr ht'') _) (sub_pos.mpr (Nat.cast_lt.mpr h))
        (sub_nonneg.mpr ((ho _ _ (lt_of_le_of_ne h' hny)).le.trans (ho _ _ h).le))
    · omega
    · omega
    · rw [← neg_mul_neg,← neg_mul_neg (w x-w y)]
      simp only [neg_sub]
      exact prod (sub_lt_sub_right (ho _ _ (lt_of_le_of_ne h' (Ne.symm hny))) _)
        (sub_le_sub_right (Nat.cast_le.mpr ht'') _) (sub_pos.mpr (Nat.cast_lt.mpr h))
        (sub_nonneg.mpr ((ho _ _ h).le.trans (wm _ _ h')))
  by_cases hyz : y = z
  · rw [hyz] at ey le eq
    rw [ey] at le eq
    have le' : (w x-w z)*((alternating n x : ℚ)-alternating n z) ≤
        (w x-w z)*((alternating n x : ℚ)-a x) := by
      rw [hσ x]
      rcases next_digit hz ht with ⟨h,h'⟩|⟨h,h'⟩
      · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr h') _)
          (sub_nonneg.mpr (ho _ _ h).le)
      · exact mul_le_mul_of_nonpos_left (sub_le_sub_left (Nat.cast_le.mpr h') _)
          (sub_nonpos.mpr (ho _ _ h).le)
    exact ⟨le'.trans le,fun h => eq (le.antisymm (h ▸ le'))⟩
  · exact ⟨(strict hyz).le.trans le,fun h => False.elim ((lt_of_lt_of_le (strict hyz) le).ne h)⟩

lemma ordered_weights {n : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n)
    (ha : Legal n (n+1) a) (safe : Safe n (qn n) (code 1 (qn n) a)) :
    Ordered (fun i : Fin n => weight n 1 (baseRow n * rowSeries n a) i.val) := by
  let B := baseRow n
  let G := rowSeries n a
  let J := B*G
  have good := base_good hn
  have hs := qsmall (by omega : 10 ≤ n)
  have hstep (k : ℕ) (hk : k+2 < n) : (1:ℚ)^2 * atQ k J < atQ (k+2) J :=
    pos_gap (qnpos n) hs good safe (unit_code ha) k hk.le
  have hpos (k) (hk : k < n) : 0 < atQ k J := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp [J, B,G,baseRow,rowSeries,conv]
      | 1 =>
        rw [show J = B*G from rfl, conv]
        simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self]
        change 0 < atQ 0 B * atQ 1 G + atQ 1 B * atQ 0 G
        have h1 := good.first
        change _ ≤ atQ 1 B at h1
        have h2 : 0 ≤ atQ 1 G := safe.nonneg 1 (by omega)
        rw [show atQ 0 B = 1 from gen_zero _,show atQ 0 G = 1 from gen_zero _]
        linarith
      | k+2 => exact lt_trans (mul_pos (pow_pos (by norm_num : (0:ℚ)<1) 2) (ih k (by omega) (by omega))) (hstep k hk)
  intro x y h
  rw [← zig_zero] at h
  exact zig_order (by norm_num : (0:ℚ)<1) hpos hstep x y h

lemma adjacent_gain {n i : ℕ} (J : Series) (hi : i+2 < n) :
    (weight n 1 J i - weight n 1 J (i+2)) *
      ((alternating n i : ℚ) - alternating n (i+2)) = atQ (n-1-i) (gap 1 J) := by
  have h := gap_eq 1 J (n-1-(i+2))
  rw [show n-1-(i+2)+2=n-1-i by omega,one_pow,one_mul] at h
  rw [h,weight,weight,pow_add]
  by_cases e : i%2 = 0
  · have a : alternating n i = alternating n (i+2)+1 := by
      unfold alternating; split_ifs <;> omega
    rw [a,(show Even i from ⟨i/2,by omega⟩).neg_pow]
    push_cast; ring
  · have a : alternating n (i+2) = alternating n i+1 := by
      unfold alternating; split_ifs <;> omega
    rw [a,(show Odd i from ⟨i/2,by omega⟩).neg_pow]
    push_cast; ring

def FirstChange (n : ℕ) (a : ℕ → ℕ) (i : ℕ) :=
  (∀ j, j < i → a j = alternating n j) ∧ a i ≠ alternating n i

lemma first_bound {n i : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n (n+1) a)
    (hs : Safe n (qn n) (code 1 (qn n) a)) (hi : i+2 < n) (e : FirstChange n a i) :
    atQ (n-1-i) (gap 1 (baseRow n * rowSeries n a)) ≤ loss n (n+1) a ∧
    (atQ (n-1-i) (gap 1 (baseRow n * rowSeries n a)) = loss n (n+1) a →
      ∀ j, j < n → a j = alternating n (Equiv.swap i (i+2) j)) := by
  let x : Fin n := ⟨i,by omega⟩
  let z : Fin n := ⟨i+2,hi⟩
  rw [← adjacent_gain _ hi,loss_score hn]
  obtain ⟨le,eq⟩ := nearest hn ha (ordered_weights hn ha hs) x z rfl e.1 e.2
  refine ⟨le,fun h j hj => ?_⟩
  have t := eq h (Equiv.swap x z ⟨j,hj⟩)
  rw [Equiv.swap_apply_self] at t
  have id : (Equiv.swap x z ⟨j,hj⟩).val = Equiv.swap i (i+2) j := by
    simp only [Equiv.swap_apply_def,x,z,Fin.mk.injEq]
    split_ifs <;> rfl
  rwa [id] at t

lemma first_exists {n m : ℕ} {a : ℕ → ℕ} (h : ¬ ∀ i, i < m → a i = alternating n i) :
    ∃ i, i < m ∧ FirstChange n a i := by
  push_neg at h
  exact ⟨Nat.find h,(Nat.find_spec h).1,fun j hj => by
    by_contra ne
    exact Nat.find_min h hj ⟨hj.trans (Nat.find_spec h).1,ne⟩,(Nat.find_spec h).2⟩

theorem top_window {n b : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n b a)
    (hit : loss n b a ≤ cutoff (qn n)) :
    b = n+1 ∧ ∀ i, i < n-4 → a i = alternating n i := by
  rw [loss,div_le_iff₀ (qnpos n)] at hit
  obtain ⟨rfl,hs⟩ := qualify hn (fifth_exclusion hn) ha (by unfold fifthTarget; linarith)
  refine ⟨rfl,?_⟩
  by_contra h
  obtain ⟨i,hi,e⟩ := first_exists h
  have sep := separated hn ha hs (show 4 ≤ n-1-i by omega) (by omega) (by
    rw [show n-1-(n-1-i)=i by omega]; exact e.1)
  have t := sep.trans_le (first_bound hn ha hs (by omega : i+2<n) e).1
  exact (not_lt_of_ge ((div_le_iff₀ (qnpos n)).mpr hit)) t

abbrev Moves (m : ℕ) := Equiv.Perm (Fin m)

def back (n k : ℕ) := n-1-k

def place {m : ℕ} (n : ℕ) (p : Moves m) (i : ℕ) :=
  if h : back n i < m then back n (p ⟨back n i,h⟩).val else i

def moved {m : ℕ} (n : ℕ) (p : Moves m) (i : ℕ) := alternating n (place n p i)

def Matches (n b : ℕ) (a c : ℕ → ℕ) :=
  b = n+1 ∧ ∀ i, i < n → a i = c i

lemma moved_early {n m i : ℕ} (p : Moves m) (hi : i < n-m) : moved n p i = alternating n i := by
  rw [moved,place,dif_neg (by unfold back; omega)]

lemma moved_tail {n m : ℕ} (p : Moves m) (h : m ≤ n) (k : Fin m) :
    moved n p (back n k) = alternating n (back n (p k)) := by
  have he : back n (back n k) = k.val := by unfold back; omega
  simp [moved,place,he]

lemma legal_moved {n m : ℕ} (hn : 11 ≤ n) (hm : m ≤ n) (p : Moves m) :
    Legal n (n+1) (moved n p) := by
  have hc := (attained hn).1
  have bound (i : ℕ) (hi : i < n) : place n p i < n := by
    unfold place back
    split <;> omega
  have inv (i : ℕ) (hi : i < n) : place n p.symm (place n p i) = i := by
    by_cases h : back n i < m
    · rw [show place n p i = _ from place.eq_1 n p i,dif_pos h]
      let j : Fin m := ⟨back n i,h⟩
      have e : back n (back n (p j).val) = (p j).val := by unfold back; omega
      change place n p.symm (back n (p j).val) = i
      simp [place,e,j]
      all_goals unfold back; omega
    · rw [show place n p i = _ from place.eq_1 n p i,dif_neg h,place,dif_neg h]
  refine ⟨hc.bpos,hc.bmax,fun i hi => hc.pos _ (bound i hi),
    fun i hi => hc.upper _ (bound i hi),fun i hi => hc.skip _ (bound i hi),?_⟩
  intro i j hi hj e
  have t := hc.inj _ _ (bound i hi) (bound j hj) e
  exact (inv i hi).symm.trans ((congrArg (place n p.symm) t).trans (inv j hj))

lemma realize {n m : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (hm : m ≤ n) (ha : Legal n (n+1) a)
    (e : ∀ i, i < n-m → a i = alternating n i) :
    ∃ p : Moves m, Matches n (n+1) a (moved n p) := by
  obtain ⟨σ,hσ⟩ := ha.perm (attained hn).1
  let f (k : Fin m) : Fin n := ⟨back n k.val, by unfold back; omega⟩
  have hi (k : Fin m) : n-m ≤ (σ (f k)).val := by
    by_contra! h
    have he := ha.inj _ _ (σ (f k)).isLt (f k).isLt ((e _ h).trans (hσ (f k)).symm)
    have : n-m ≤ (f k).val := by dsimp [f,back]; omega
    omega
  let g (k : Fin m) : Fin m := ⟨back n (σ (f k)).val, by unfold back; have := hi k; omega⟩
  have hg (k : Fin m) : back n (g k).val = (σ (f k)).val := by
    dsimp only [g,back]; omega
  have inj : Function.Injective g := by
    intro i j h
    have h' := σ.injective (show σ (f i) = σ (f j) by
      apply Fin.ext; rw [← hg,← hg,h])
    have he := congrArg Fin.val h'
    dsimp [f,back] at he
    apply Fin.ext; omega
  let p : Moves m := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨inj,rfl⟩)
  refine ⟨p,rfl,fun i hi => ?_⟩
  by_cases h : i < n-m
  · rw [moved_early p h,e i h]
  let k : Fin m := ⟨back n i,by unfold back; omega⟩
  have he : back n k.val = i := by dsimp [k,back];omega
  rw [← he,moved_tail p hm]
  change a (f k).val = alternating n (back n (g k).val)
  rw [hσ,hg]

def offset (k : ℕ) : ℤ := (-1:ℤ)^k * ↑((k+1)/2)

lemma offset_eq {n k : ℕ} (h : k < n) :
    (-1:ℚ)^(n-1)*((alternating n (back n k) : ℚ) - alternating n (n-1)) = offset k := by
  have e (i : ℕ) : (-1:ℚ)^i = if i%2=0 then 1 else -1 := by
    split
    · rw [(show Even i from ⟨i/2,by omega⟩).neg_pow,one_pow]
    · rw [(show Odd i from ⟨i/2,by omega⟩).neg_pow,one_pow]
  unfold offset
  rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [e,e]
  unfold alternating back
  split_ifs <;> simp only [one_mul,neg_mul,neg_sub] <;>
    first | (rw [sub_eq_iff_eq_add]; norm_cast; omega) |
      (rw [← neg_inj,neg_sub,neg_neg,sub_eq_iff_eq_add]; norm_cast; omega)

def squareCoeff (q : ℚ) (k : ℕ) := dot (model q 0) (model q 0) k

def tailLoss {m : ℕ} (q : ℚ) (p : Moves m) :=
  ∑ k : Fin m, ((offset k.val : ℚ) - offset (p k).val) * (-1:ℚ)^k.val * squareCoeff q k.val

lemma matches_value {n b : ℕ} {a c : ℕ → ℕ} (e : Matches n b a c) :
    value n b a = value n (n+1) c := by
  rw [e.1]
  unfold value det
  congr 1
  ext i j
  simp only [ht,Matrix.of_apply,e.2 (j.val-i.val) (by omega)]

lemma matches_loss {n b : ℕ} {a c : ℕ → ℕ} (e : Matches n b a c) :
    loss n b a = loss n (n+1) c := by rw [loss,loss,matches_value e]

theorem tail_formula {n m : ℕ} (hn : 11 ≤ n) (hm : 2*m ≤ n+1) (p : Moves m) :
    loss n (n+1) (moved n p) = tailLoss (qn n) p := by
  let a := moved n p
  let J := baseRow n * rowSeries n a
  let f (i : ℕ) := weight n 1 J i * (alternating n i : ℚ) - weight n 1 J i * (a i : ℚ)
  have e (i : ℕ) (hi : i < n-m) : a i = alternating n i := moved_early p hi
  rw [loss_score hn]
  unfold score
  rw [← sum_sub_distrib]
  change (∑ i : Fin n, f i) = _
  rw [Fin.sum_univ_eq_sum_range,← sum_range_reflect]
  have cut : (∑ i ∈ range m, f (back n i)) = ∑ i ∈ range n, f (back n i) := by
    apply sum_subset (range_mono (by omega))
    intro i hi he
    simp only [mem_range] at hi he
    unfold f; rw [e _ (by unfold back;omega),sub_self]
  change (∑ i ∈ range n, f (back n i)) = _
  rw [← cut,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  have hk : k.val < n := by omega
  have h : n-1-back n k.val = k.val := by unfold back; omega
  have he : atQ k.val J = squareCoeff (qn n) k.val :=
    (mixed_eq e (by omega : k.val ≤ n-m)).trans (square_model hn hk.le)
  have sign : (-1:ℚ)^(back n k.val) = (-1:ℚ)^(n-1) * (-1:ℚ)^k.val := by
    rw [show n-1=back n k.val+k.val by unfold back;omega,pow_add,mul_assoc,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
  unfold f
  rw [← mul_sub,weight,h,he,sign,show a (back n k.val) = _ from moved_tail p (by omega) k,
    ← offset_eq hk,← offset_eq (show (p k).val < n by omega)]
  ring

def stay : Moves 4 := Equiv.refl _
def t02 : Moves 4 := Equiv.swap 0 2
def t13 : Moves 4 := Equiv.swap 1 3
def t01 : Moves 4 := Equiv.swap 0 1
def both : Moves 4 := t02.trans t13

namespace Cert

def sqP (k : ℕ) := dotP (pol 0) (pol 0) k

def tailP {m : ℕ} (p : Moves m) : P :=
  (List.finRange m).foldr (fun i t => plus (scale
    (((offset i.val : ℚ)-offset (p i).val) * (-1:ℚ)^i.val) (sqP i.val)) t) []

lemma ev_tail (q : ℚ) {m : ℕ} (p : Moves m) : ev q (tailP p) = tailLoss q p := by
  let f := fun i : Fin m =>
    ((offset i.val : ℚ)-offset (p i).val) * (-1:ℚ)^i.val * squareCoeff q i.val
  have h (l : List (Fin m)) : ev q (l.foldr (fun i t => plus (scale
      (((offset i.val : ℚ)-offset (p i).val) * (-1:ℚ)^i.val) (sqP i.val)) t) []) =
      (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldr_cons,ev_plus,ih]
      simp only [ev_scale,sqP,dotP_eval,eval_pol,
        List.map_cons,List.sum_cons,f,squareCoeff]
  rw [tailP,h,← List.ofFn_eq_map,List.sum_ofFn]; rfl

def zoom : P → P
  | [] => []
  | a::l => a :: scale 5 (zoom l)

lemma ev_zoom (q : ℚ) (p : P) : ev (q/5) (zoom p) = ev q p := by
  induction p with
  | nil => rfl
  | cons a l ih => rw [zoom,ev,ev_scale,ih,ev];ring

lemma small_positive {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/12)
    {p : P} (h : positive (zoom p) = true) : 0 < ev q p := by
  rw [← ev_zoom]
  exact valid (div_pos hq (by norm_num)) (by linarith) h

def extraCheck (p : Moves 4) :=
  decide (p = stay ∨ p = t02 ∨ p = t13 ∨ p = t01 ∨ p = both) ||
  positive (zoom (minus (tailP p) (tailP both)))

lemma extra_pass : ∀ p : Moves 4, extraCheck p = true := by native_decide

lemma small_eval (q : ℚ) :
    tailLoss q stay = 0 ∧ tailLoss q t02 = alpha q ∧ tailLoss q t13 = beta q ∧
    tailLoss q t01 = gamma q ∧ tailLoss q both = cutoff q := by
  have h : tailP stay = [0,0,0,0] ∧ tailP t02 = [2,-8,3,0] ∧
      tailP t13 = [4,-20,18,-4] ∧ tailP t01 = [3,-2,0,0] ∧
      tailP both = [6,-28,21,-4] := by native_decide
  simp only [← ev_tail,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,
    ev,cutoff,alpha,beta,gamma]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end Cert

lemma ranking {n : ℕ} (hn : 11 ≤ n) :
    let q := qn n
    0 < alpha q ∧ alpha q < beta q ∧ alpha q < gamma q ∧
      gamma q < cutoff q ∧ beta q < cutoff q ∧
      (if n ≤ 15 then beta q < gamma q else gamma q < beta q) := by
  intro q
  have h : 0 < q := qnpos n
  have u : q ≤ 1/12 := q_upper hn
  have a : 0 < alpha q := by unfold alpha; nlinarith [sq_nonneg q]
  have h2 := mul_le_mul_of_nonneg_right u h.le
  have h3 := mul_le_mul_of_nonneg_right u (sq_nonneg q)
  have b : alpha q < beta q := by unfold alpha beta; nlinarith [sq_nonneg q]
  have c : alpha q < gamma q := by unfold alpha gamma; nlinarith
  have d : gamma q < cutoff q := by unfold cutoff alpha beta gamma; nlinarith [sq_nonneg q]
  refine ⟨a,b,c,d,by unfold cutoff; linarith,?_⟩
  split
  · have t : ∀ n < 16, 11 ≤ n → beta (qn n) < gamma (qn n) := by native_decide
    exact t n (by omega) hn
  · have h16 : (16 : ℚ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
    have uq : q ≤ 1/17 := by
      unfold q at *
      nlinarith [qscale n,mul_le_mul_of_nonneg_right h16 h.le]
    unfold gamma beta
    nlinarith [sq_nonneg (q-1/17)]

theorem top_five {n b : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n b a) :
    loss n b a ≤ cutoff (qn n) ↔
      Matches n b a (moved n stay) ∨ Matches n b a (moved n t02) ∨
      Matches n b a (moved n t13) ∨ Matches n b a (moved n t01) ∨
      Matches n b a (moved n both) := by
  have ht := Cert.small_eval (qn n)
  constructor
  · intro h
    obtain ⟨rfl,hp⟩ := top_window hn ha h
    obtain ⟨p,he⟩ := realize hn (by omega : 4 ≤ n) ha hp
    rw [matches_loss he,tail_formula hn (by omega)] at h
    have t := Cert.extra_pass p
    simp only [Cert.extraCheck,Bool.or_eq_true,decide_eq_true_eq] at t
    rcases t with (rfl|rfl|rfl|rfl|rfl)|ex
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr he)))
    · have g := Cert.small_positive (qnpos n) (q_upper hn) ex
      rw [Cert.ev_minus,Cert.ev_tail,Cert.ev_tail,ht.2.2.2.2,sub_pos] at g
      exact False.elim (not_le_of_gt g h)
  · obtain ⟨h0,h1,h2,h3,h4,_⟩ := ranking hn
    rintro (e|e|e|e|e) <;> rw [matches_loss e,tail_formula hn (by omega)] <;>
      linarith [ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2]

def runner (n i : ℕ) := alternating n (Equiv.swap (n-3) (n-1) i)

def secondValue (n : ℕ) :=
  solution n - (2*(n:ℚ)^2 - 4*n - 3) * ((n:ℚ)+1)^(n-3)

lemma moved_stay {n : ℕ} (_hn : 11 ≤ n) (i : ℕ) (hi : i < n) :
    moved n stay i = alternating n i := by
  unfold moved place stay
  split
  · simp only [Equiv.refl_apply]
    congr 1; unfold back; omega
  · rfl

lemma moved_runner {n : ℕ} (hn : 11 ≤ n) (i : ℕ) (hi : i < n) :
    moved n t02 i = runner n i := by
  unfold moved place t02 runner
  congr 1
  simp only [Equiv.swap_apply_def,Fin.ext_iff,Fin.val_zero,show (2:Fin 4).val = 2 by rfl]
  split_ifs <;> simp_all only [Fin.val_zero,show (2:Fin 4).val = 2 by rfl] <;>
    unfold back at * <;> omega

lemma loss_identity {n : ℕ} (hn : 11 ≤ n) (b : ℕ) (a : ℕ → ℕ) :
    value n b a = solution n - ((n:ℚ)+1)^(n-1) * loss n b a := by
  have e := target_value n
  rw [winner_zero hn,Nat.sub_zero,coefficient_formula hn] at e
  have pq := qnpos n
  have ne := pq.ne'
  have h : ((n:ℚ)+1)^(n-1) * qn n ^ n = qn n := by
    conv_lhs => rhs; arg 2; rw [show n=(n-1)+1 by omega]
    rw [pow_succ,← mul_assoc,← mul_pow,qscale,one_pow,one_mul]
  unfold loss
  rw [e,← mul_div_assoc,mul_sub,← mul_assoc,← mul_assoc _ _ (value _ _ _),h]
  field_simp
  ring

lemma second_identity {n : ℕ} (hn : 11 ≤ n) :
    secondValue n = solution n - ((n:ℚ)+1)^(n-1) * alpha (qn n) := by
  rw [secondValue,show n-1 = n-3+2 by omega,pow_add,alpha,qn]
  field_simp
  ring

theorem runner_attained {n : ℕ} (hn : 11 ≤ n) :
    Legal n (n+1) (runner n) ∧ value n (n+1) (runner n) = secondValue n := by
  have e := moved_runner hn
  have h := legal_moved hn (by omega) t02
  constructor
  · refine ⟨h.bpos,h.bmax,?_,?_,?_,?_⟩
    · intro i hi; rw [← e i hi];exact h.pos _ hi
    · intro i hi; rw [← e i hi];exact h.upper _ hi
    · intro i hi; rw [← e i hi];exact h.skip _ hi
    · intro i j hi hj; rw [← e i hi,← e j hj];exact h.inj _ _ hi hj
  · rw [← matches_value (show Matches n (n+1) (moved n t02) (runner n) from ⟨rfl,e⟩),
      loss_identity hn,tail_formula hn (by omega),(Cert.small_eval _).2.1,second_identity hn]

theorem unique_second {n b : ℕ} {a : ℕ → ℕ} (hn : 11 ≤ n) (ha : Legal n b a)
    (ne : ¬ Matches n b a (alternating n)) :
    value n b a ≤ secondValue n ∧
    (value n b a = secondValue n ↔ Matches n b a (runner n)) := by
  by_cases he : Matches n b a (runner n)
  · have h := (matches_value he).trans (runner_attained hn).2
    exact ⟨h.le,iff_of_true h he⟩
  have hl : alpha (qn n) < loss n b a := by
    obtain ⟨_,hb,hg,_,hc,_⟩ := ranking hn
    by_contra! hl
    rcases (top_five hn ha).mp (hl.trans (hb.trans hc).le) with h|h|h|h|h
    · exact ne ⟨h.1,fun i hi => (h.2 i hi).trans (moved_stay hn i hi)⟩
    · exact he ⟨h.1,fun i hi => (h.2 i hi).trans (moved_runner hn i hi)⟩
    · rw [matches_loss h,tail_formula hn (by omega),(Cert.small_eval _).2.2.1] at hl
      exact not_le_of_gt hb hl
    · rw [matches_loss h,tail_formula hn (by omega),(Cert.small_eval _).2.2.2.1] at hl
      exact not_le_of_gt hg hl
    · rw [matches_loss h,tail_formula hn (by omega),(Cert.small_eval _).2.2.2.2] at hl
      exact not_le_of_gt (hb.trans hc) hl
  have lt : value n b a < secondValue n := by
    rw [loss_identity hn,second_identity hn]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left hl (by positivity)) _
  exact ⟨lt.le,iff_of_false lt.ne he⟩

def thirdMove (n : ℕ) := if n ≤ 15 then t13 else t01
def fourthMove (n : ℕ) := if n ≤ 15 then t01 else t13

/-- Strict order, legal witnesses, and exclusion of every other row (including ties). -/
theorem five_in_order {n : ℕ} (hn : 11 ≤ n) :
    let detOf := fun p : Moves 4 => value n (n+1) (moved n p)
    (∀ p : Moves 4, Legal n (n+1) (moved n p)) ∧
    detOf stay > detOf t02 ∧ detOf t02 > detOf (thirdMove n) ∧
    detOf (thirdMove n) > detOf (fourthMove n) ∧ detOf (fourthMove n) > detOf both ∧
    ∀ b a, Legal n b a → detOf both ≤ value n b a →
      Matches n b a (moved n stay) ∨ Matches n b a (moved n t02) ∨
      Matches n b a (moved n (thirdMove n)) ∨ Matches n b a (moved n (fourthMove n)) ∨
      Matches n b a (moved n both) := by
  intro detOf
  have eq (p : Moves 4) : detOf p = solution n - ((n:ℚ)+1)^(n-1)*tailLoss (qn n) p := by
    rw [show detOf p = _ from loss_identity hn (n+1) (moved n p),tail_formula hn (by omega)]
  have hpos : 0 < ((n:ℚ)+1)^(n-1) := by positivity
  have ord (x y : Moves 4) (h : tailLoss (qn n) x < tailLoss (qn n) y) : detOf x > detOf y := by
    rw [eq,eq]; exact sub_lt_sub_left (mul_lt_mul_of_pos_left h hpos) _
  obtain ⟨e0,ea,eb,eg,ec⟩ := Cert.small_eval (qn n)
  obtain ⟨h0,hb,hg,hg',hb',ho⟩ := ranking hn
  refine ⟨legal_moved hn (by omega),ord _ _ (by rwa [e0,ea]),ord _ _ ?_,
    ord _ _ ?_,ord _ _ ?_,?_⟩
  · unfold thirdMove;split <;> simp only [ea,eb,eg] <;> assumption
  · unfold thirdMove fourthMove;split <;> simp_all only [if_true,if_false]
  · unfold fourthMove;split <;> simp only [ec,eb,eg] <;> assumption
  · intro b a ha ht
    rw [eq,ec,loss_identity hn] at ht
    have h := (top_five hn ha).mp (le_of_mul_le_mul_left (by linarith only [ht]) hpos)
    unfold thirdMove fourthMove
    split
    · exact h
    · exact h.imp_right (fun h => h.imp_right (fun h => or_left_comm.mp h))

#print axioms runner_attained
#print axioms unique_second
#print axioms five_in_order

namespace Stable

abbrev ZP := Polynomial ℤ

def eval (q : ℚ) := Polynomial.eval₂RingHom (Int.castRingHom ℚ) q

@[simp] lemma eval_C (q : ℚ) (z : ℤ) : eval q (Polynomial.C z) = z := by simp [eval]
@[simp] lemma eval_X (q : ℚ) : eval q Polynomial.X = q := by simp [eval]

def input (i : ℕ) : ZP :=
  Polynomial.C ((-1:ℤ)^i) *
  ((if i%2=0 then 1 else 0) + Polynomial.C
    (if i%2=0 then -((↑(i/2):ℤ)+1) else ↑(i/2)+1) * Polynomial.X)

lemma input_eval (q : ℚ) (i : ℕ) : eval q (input i) = raw q 0 i := by
  unfold input raw
  split_ifs with h <;> simp only [map_mul,map_add,map_one,map_zero,eval_C,eval_X,
    Int.cast_pow,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,digit,dval,
    h,if_true,if_false, Nat.zero_le,Nat.cast_zero,if_neg (by decide : ¬ (0:ℕ) = 3)] <;> ring

def coeffB : ℕ → ZP
  | 0 => 1
  | k+1 => ∑ i ∈ (range (k+1)).attach, input i.val * coeffB (k-i.val)
termination_by k => k
decreasing_by omega

lemma b_step (k : ℕ) :
    coeffB (k+1) = ∑ i ∈ range (k+1), input i * coeffB (k-i) := by
  rw [coeffB]
  exact sum_attach _ (fun i => input i * coeffB (k-i))

lemma b_eval (q : ℚ) (k : ℕ) : eval q (coeffB k) = model q 0 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [coeffB,map_one,model,gen_zero]
    | succ k =>
      rw [b_step,map_sum,model,gen_step]
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul,input_eval,ih _ (by omega)]
      rfl

lemma input_degree (i : ℕ) : (input i).natDegree ≤ 1 := by
  unfold input
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  apply Polynomial.natDegree_add_le_of_degree_le
  · split <;> simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

lemma b_lead (k : ℕ) :
    (coeffB k).natDegree ≤ k ∧ (coeffB k).coeff k = (-1:ℤ)^k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [coeffB]
    | succ k =>
      rw [b_step]
      have bound (i : ℕ) : (input i * coeffB (k-i)).natDegree ≤ 1 + (k-i) :=
        Polynomial.natDegree_mul_le_of_le (input_degree i) (ih _ (by omega)).1
      constructor
      · apply Polynomial.natDegree_sum_le_of_forall_le
        exact fun i _ => (bound i).trans (by omega)
      · rw [Polynomial.finset_sum_coeff,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
        · rw [Nat.sub_zero,show k+1=1+k by omega,
            Polynomial.coeff_mul_of_natDegree_le (input_degree 0) (ih k (by omega)).1,
            (ih k (by omega)).2,pow_add]
          simp [input,Polynomial.coeff_add,Polynomial.coeff_one]
        · intro i hi h
          have := mem_range.mp hi
          exact Polynomial.coeff_eq_zero_of_natDegree_lt ((bound i).trans_lt (by omega))

def square (k : ℕ) := ∑ i ∈ range (k+1), coeffB i * coeffB (k-i)

lemma square_eval (q : ℚ) (k : ℕ) : eval q (square k) = squareCoeff q k := by
  simp only [square,squareCoeff,dot,map_sum,map_mul,b_eval]

lemma square_lead (k : ℕ) : (square k).natDegree ≤ k ∧
    (square k).coeff k = ((k:ℤ)+1)*(-1:ℤ)^k := by
  unfold square
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have := mem_range.mp hi
    exact (Polynomial.natDegree_mul_le_of_le (b_lead i).1 (b_lead (k-i)).1).trans (by omega)
  · rw [Polynomial.finset_sum_coeff]
    have term (i : ℕ) (hi : i ∈ range (k+1)) :
        (coeffB i * coeffB (k-i)).coeff k = (-1:ℤ)^k := by
      have := mem_range.mp hi
      have h := Polynomial.coeff_mul_of_natDegree_le (b_lead i).1 (b_lead (k-i)).1
      rw [(b_lead i).2,(b_lead (k-i)).2,← pow_add,Nat.add_sub_of_le (by omega : i ≤ k)] at h
      exact h
    rw [sum_congr rfl term]
    simp

def lossPoly {m : ℕ} (p : Moves m) :=
  ∑ i : Fin m, Polynomial.C ((offset i.val-offset (p i).val)*(-1:ℤ)^i.val) * square i.val

lemma poly_eval {m : ℕ} (p : Moves m) (q : ℚ) : eval q (lossPoly p) = tailLoss q p := by
  simp [lossPoly,map_sum,square_eval,tailLoss]

lemma offset_inj : Function.Injective offset := by
  have e (i : ℕ) : (-1:ℤ)^i = if i%2=0 then 1 else -1 := by
    split
    · rw [(show Even i from ⟨i/2,by omega⟩).neg_pow,one_pow]
    · rw [(show Odd i from ⟨i/2,by omega⟩).neg_pow,one_pow]
  intro i j h
  rw [offset,offset,e,e] at h
  split_ifs at h <;> simp only [one_mul,neg_mul] at h <;> omega

theorem leading_difference {m : ℕ} {p r : Moves m} (s : Fin m)
    (he : ∀ i, s < i → p i = r i) :
    (lossPoly p - lossPoly r).coeff s.val =
      ((s.val:ℤ)+1)*(offset (r s).val-offset (p s).val) := by
  rw [Polynomial.coeff_sub,lossPoly,lossPoly,Polynomial.finset_sum_coeff,
    Polynomial.finset_sum_coeff,← sum_sub_distrib,sum_eq_single_of_mem s (mem_univ s)]
  · rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,(square_lead _).2]
    have h : ((-1:ℤ)^s.val)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
    linear_combination (((s.val:ℤ)+1)*(offset (r s).val-offset (p s).val))*h
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt ((square_lead _).1.trans_lt (show i.val < s.val from h))]
      ring
    · rw [he i h,sub_self]

theorem distinct_poly {m : ℕ} : Function.Injective (lossPoly (m:=m)) := by
  intro p r h
  by_contra ne
  have hx : ∃ i, p i ≠ r i := by
    by_contra! he
    exact ne (Equiv.ext he)
  obtain ⟨i,hi⟩ := hx
  let a := univ.filter (fun i => p i ≠ r i)
  have ha : a.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let s := a.max' ha
  have hs := (mem_filter.mp (max'_mem a ha)).2
  have he (i) (hi : s < i) : p i = r i := by
    by_contra hn
    exact not_le_of_gt hi (le_max' a i (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have d := leading_difference s he
  rw [h,sub_self,Polynomial.coeff_zero] at d
  have eq : offset (r s).val = offset (p s).val :=
    sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left (by omega))
  exact hs (Fin.ext (offset_inj eq.symm))

end Stable

namespace Stable

lemma diff_linear {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) {j : ℕ} (h0 : 1 ≤ j)
    (hj : j ≤ 3) {k : ℕ} (hk : 8 ≤ k) : ((k:ℚ)-2)*q < diff q j k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num;exact (diff_lower hq hu h0 hj le_rfl).1
  | succ k hk ih =>
    obtain ⟨h,h'⟩ := diff_lower hq hu h0 hj hk
    push_cast;linarith

lemma cg_linear {q : ℚ} (hq : 0 < q) (hu : q ≤ 1/60) {i : ℕ} (hi : 6 ≤ i) :
    (i:ℚ) < cg q 0 i := by
  induction i, hi using Nat.le_induction with
  | base => norm_num;linarith [(cg_lower hq hu le_rfl).1]
  | succ k hk ih =>
    obtain ⟨h,h'⟩ := cg_lower hq hu hk
    push_cast;linarith

lemma bounded_exclusion {n : ℕ} (hn : 60 ≤ n) :
    Exclusion n (target n - qn n * ((n:ℚ)-2)) := by
  have hq := qnpos n
  have hu := q_large hn
  rw [target_model (by omega : 11 ≤ n)]
  have low (j : ℕ) (h0 : 1 ≤ j) (hj : j ≤ 3) :
      model (qn n) j n < model (qn n) 0 n - qn n * ((n:ℚ)-2) := by
    have g := diff_linear hq hu h0 hj (show 8 ≤ n by omega)
    unfold diff at g
    linarith
  constructor
  · rw [dn_eq (by omega),← model_three]; exact low 3 (by decide) (by decide)
  · intro j h0 hj
    rw [model_eq (by omega) hj n le_rfl]
    exact low j h0 (by omega)
  · intro j _ a ha
    rcases uniform_ok hn (code_inside ha) with hs|hs
    · exact Or.inl hs
    · exact Or.inr (lt_of_le_of_lt hs (by linarith [beats_extra hq hu n hn,qscale n]))

theorem bounded_window {n b c : ℕ} {a : ℕ → ℕ} (hn : 60 ≤ n) (hc : c+9 ≤ n)
    (ha : Legal n b a) (hit : loss n b a ≤ (c:ℚ)) :
    b = n+1 ∧ ∀ i, i < n-(c+9) → a i = alternating n i := by
  have hcn : (c:ℚ)+9 ≤ n := by exact_mod_cast hc
  have hl := (div_le_iff₀ (qnpos n)).mp hit
  obtain ⟨rfl,hs⟩ := qualify (by omega) (bounded_exclusion hn) ha (by
    have h := mul_le_mul_of_nonneg_right (show (c:ℚ) ≤ n-2 by linarith) (qnpos n).le
    linarith)
  refine ⟨rfl,?_⟩
  by_contra h
  obtain ⟨i,hi,e⟩ := first_exists h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n-1-i by omega)
  have u := (first_bound (by omega) ha hs (by omega : i+2<n) e).1
  rw [hk] at u
  have v := (single_lower (by omega) ha hs (by omega : k+3<n)).trans (u.trans hit)
  have hu := q_large hn
  have hc' : (c:ℚ)+2 ≤ ↑(k+1) := by exact_mod_cast (show c+2 ≤ k+1 by omega)
  linarith [cg_linear (qnpos n) hu (show 6 ≤ k+1 by omega)]

lemma poly_bound (p : ZP) : ∃ c : ℕ, ∀ n : ℕ, |eval (qn n) p| ≤ c := by
  induction p using Polynomial.induction_on' with
  | add p r ih ih' =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨d,g⟩ := ih'
    refine ⟨c+d,fun n => ?_⟩
    rw [map_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (h n) (g n))
  | monomial k a =>
    obtain ⟨c,h⟩ := exists_nat_gt |(a:ℚ)|
    refine ⟨c,fun n => ?_⟩
    have hu : qn n ≤ 1 := by
      unfold qn
      exact one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) (by simp) |>.trans (by norm_num)
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,eval_C,eval_X,abs_mul,
      abs_of_nonneg (pow_nonneg (qnpos n).le k)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (qnpos n).le hu)).trans h.le

lemma poly_sign (p : ZP) (hp : p ≠ 0) :
    ∃ l : ℕ, (∀ n ≥ l, 0 < eval (qn n) p) ∨ (∀ n ≥ l, eval (qn n) p < 0) := by
  suffices ∀ k : ℕ, ∀ f : ZP, f.natDegree ≤ k → f ≠ 0 →
      ∃ l : ℕ, (∀ n ≥ l, 0 < eval (qn n) f) ∨ (∀ n ≥ l, eval (qn n) f < 0) from
    this _ p le_rfl hp
  intro k
  induction k with
  | zero =>
    intro f hf hn
    have eq := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    have h : f.coeff 0 ≠ 0 := fun e => hn (by rw [eq,e,map_zero])
    refine ⟨0,?_⟩
    rcases lt_or_gt_of_ne h with h|h
    · right; intro n _; rw [eq,eval_C];exact_mod_cast h
    · left; intro n _; rw [eq,eval_C];exact_mod_cast h
  | succ k ih =>
    intro f hf hn
    have e (n : ℕ) : eval (qn n) f = eval (qn n) f.divX * qn n + ↑(f.coeff 0) := by
      have h := congrArg (eval (qn n)) (Polynomial.divX_mul_X_add f)
      rwa [map_add,map_mul,eval_X,eval_C,eq_comm] at h
    by_cases h : f.coeff 0 = 0
    · have hx : f.divX ≠ 0 := by
        intro eq;apply hn
        have he := Polynomial.divX_mul_X_add f
        rw [eq,zero_mul,h,map_zero,add_zero] at he
        exact he.symm
      obtain ⟨l,hl⟩ := ih f.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one];omega) hx
      refine ⟨l,?_⟩
      rcases hl with hl|hl
      · left;intro n hn;rw [e,h,Int.cast_zero,add_zero];exact mul_pos (hl n hn) (qnpos n)
      · right;intro n hn;rw [e,h,Int.cast_zero,add_zero];exact mul_neg_of_neg_of_pos (hl n hn) (qnpos n)
    obtain ⟨c,hc⟩ := poly_bound f.divX
    have hsmall (n : ℕ) (hn : c ≤ n) : |eval (qn n) f.divX * qn n| < 1 := by
      rw [abs_mul,abs_of_pos (qnpos n)]
      have lt : |eval (qn n) f.divX| < (n:ℚ)+1 :=
        (hc n).trans_lt (by linarith [Nat.cast_le (α:=ℚ) |>.mpr hn])
      exact (mul_lt_mul_of_pos_right lt (qnpos n)).trans_eq (qscale n)
    refine ⟨c,?_⟩
    rcases lt_or_gt_of_ne h with h|h
    · right;intro n hn;rw [e]
      have hu : (f.coeff 0:ℚ) ≤ -1 := by exact_mod_cast (show f.coeff 0 ≤ -1 by omega)
      linarith [(abs_lt.mp (hsmall n hn)).2]
    · left;intro n hn;rw [e]
      have hl : (1:ℚ) ≤ f.coeff 0 := by exact_mod_cast (show 1 ≤ f.coeff 0 by omega)
      linarith [(abs_lt.mp (hsmall n hn)).1]

end Stable

namespace Stable

lemma family_bound (m : ℕ) :
    ∃ c : ℕ, ∀ (p : Moves m) (n : ℕ), tailLoss (qn n) p ≤ c := by
  choose c h using fun p : Moves m => poly_bound (lossPoly p)
  refine ⟨univ.sup c,fun p n => ?_⟩
  rw [← poly_eval]
  exact ((le_abs_self _).trans (h p n)).trans (Nat.cast_le.mpr (le_sup (mem_univ p)))

lemma pair_order {m : ℕ} (p r : Moves m) :
    ∃ k : ℕ, p = r ∨ (∀ n ≥ k, tailLoss (qn n) p < tailLoss (qn n) r) ∨
      (∀ n ≥ k, tailLoss (qn n) r < tailLoss (qn n) p) := by
  by_cases h : p=r
  · exact ⟨0,Or.inl h⟩
  obtain ⟨k,e⟩ := poly_sign (lossPoly p-lossPoly r) (sub_ne_zero.mpr (distinct_poly.ne h))
  simp only [map_sub,poly_eval,sub_pos,sub_neg] at e
  exact ⟨k,Or.inr e.symm⟩

theorem fixed_window (m : ℕ) :
    ∃ k : ℕ, ∃ f : Fin (Fintype.card (Moves m)) → Moves m,
      Function.Surjective f ∧ ∀ n ≥ k, StrictMono (fun i => tailLoss (qn n) (f i)) := by
  choose l hl using fun p r : Moves m => pair_order p r
  let k := univ.sup (fun p => univ.sup (l p))
  have bound (p r : Moves m) : l p r ≤ k := by
    exact (le_sup (f:=l p) (mem_univ r)).trans
      (le_sup (f:=fun p => univ.sup (l p)) (mem_univ p))
  let d := tailLoss (m:=m) (qn k)
  have hd : Function.Injective d := by
    intro p r h
    rcases hl p r with e|e|e
    · exact e
    · exact False.elim ((e k (bound p r)).ne h)
    · exact False.elim ((e k (bound p r)).ne h.symm)
  let s := univ.image d
  have hs : s.card = Fintype.card (Moves m) := (card_image_of_injective _ hd).trans card_univ
  have ex (i : Fin (Fintype.card (Moves m))) : ∃ p, d p = s.orderEmbOfFin hs i := by
    obtain ⟨p,_,h⟩ := mem_image.mp (s.orderEmbOfFin_mem hs i)
    exact ⟨p,h⟩
  choose f hf using ex
  refine ⟨k,f,?_,?_⟩
  · intro p
    have h : d p ∈ Set.range (s.orderEmbOfFin hs) := by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ (mem_univ p)
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hd ((hf i).trans hi)⟩
  · intro n hn i j hij
    have lt : d (f i) < d (f j) := by rw [hf,hf];exact (s.orderEmbOfFin hs).strictMono hij
    rcases hl (f i) (f j) with h|h|h
    · exact False.elim (lt.ne (congrArg d h))
    · exact h n ((bound _ _).trans hn)
    · exact False.elim (lt_asymm lt (h k (bound _ _)))

lemma many_below {m j n c : ℕ} (hn : 60 ≤ n) (hj : j ≤ m) (hm : 2*m ≤ n)
    (hb : ∀ (p : Moves j) (t : ℕ), tailLoss (qn t) p ≤ c)
    (hinj : Function.Injective (tailLoss (m:=j) (qn n)))
    {d : ℕ} {f : Fin d → Moves m} (hs : Function.Surjective f)
    (ho : StrictMono (fun i => tailLoss (qn n) (f i))) (i : Fin d) (hi : i.val < j) :
    tailLoss (qn n) (f i) ≤ c := by
  by_contra! h
  have ex (p : Moves j) : ∃ z : Fin i.val,
      tailLoss (qn n) (f ⟨z.val,by omega⟩) = tailLoss (qn n) p := by
    obtain ⟨r,er⟩ := realize (by omega) (by omega : m ≤ n)
      (legal_moved (by omega : 11 ≤ n) (by omega) p)
      (fun _ h => moved_early p (by omega))
    obtain ⟨z,rfl⟩ := hs r
    have e := matches_loss er
    rw [tail_formula (by omega) (by omega),tail_formula (by omega) (by omega)] at e
    have hz : z < i := ho.lt_iff_lt.mp (e.symm.trans_lt ((hb p n).trans_lt h))
    exact ⟨⟨z.val,hz⟩,e.symm⟩
  choose g hg using ex
  have inj : Function.Injective g := by
    intro p r eq
    apply hinj
    rw [← hg p,← hg r,eq]
  have le := Fintype.card_le_of_injective g inj
  simp only [Moves,Fintype.card_perm,Fintype.card_fin] at le
  exact (not_le_of_gt hi) ((Nat.self_le_factorial j).trans le)

lemma eventual_inj (m : ℕ) : ∃ k, ∀ n ≥ k, Function.Injective (tailLoss (m:=m) (qn n)) := by
  obtain ⟨k,f,hs,ho⟩ := fixed_window m
  refine ⟨k,fun n hn p r e => ?_⟩
  obtain ⟨i,rfl⟩ := hs p
  obtain ⟨j,rfl⟩ := hs r
  exact congrArg f ((ho n hn).injective e)

end Stable

/-- The first j places, in decreasing order, are realized by fixed permutations
of a common suffix, simultaneously at every sufficiently large order.
Every determinant at least as large as one on the list is accounted for. -/
theorem stable_ranks (j : ℕ) :
    ∃ m N : ℕ, ∃ p : Fin j → Moves m, ∃ P : Fin j → Polynomial ℤ,
      ∀ n ≥ N,
        (∀ i, Legal n (n+1) (moved n (p i)) ∧
          loss n (n+1) (moved n (p i)) = Stable.eval (qn n) (P i)) ∧
        StrictAnti (fun i => value n (n+1) (moved n (p i))) ∧
        (∀ (i : Fin j) b a, Legal n b a →
          value n (n+1) (moved n (p i)) ≤ value n b a →
          ∃ r : Fin j, r ≤ i ∧ Matches n b a (moved n (p r))) := by
  obtain ⟨c,hc⟩ := Stable.family_bound j
  let m := c+9+j
  have hj : j ≤ m := by unfold m;omega
  have hj' : j ≤ Fintype.card (Moves m) := by
    simp only [Moves,Fintype.card_perm,Fintype.card_fin]
    exact hj.trans (Nat.self_le_factorial m)
  obtain ⟨k,f,hs,ho⟩ := Stable.fixed_window m
  obtain ⟨l,hl⟩ := Stable.eventual_inj j
  let p := fun i : Fin j => f (Fin.castLE hj' i)
  refine ⟨m,60+2*m+k+l,p,fun i => Stable.lossPoly (p i),?_⟩
  intro n hn
  have h : 11 ≤ n := by omega
  have hm : 2*m ≤ n := by omega
  have hp : 0 < ((n:ℚ)+1)^(n-1) := by positivity
  have eq (i : Fin j) :
      value n (n+1) (moved n (p i)) =
        solution n - ((n:ℚ)+1)^(n-1)*tailLoss (qn n) (p i) := by
    rw [loss_identity h,tail_formula h (by omega)]
  refine ⟨fun i => ⟨legal_moved h (by omega) _,?_⟩,?_,?_⟩
  · rw [tail_formula h (by omega),Stable.poly_eval]
  · intro x y hxy
    dsimp only
    rw [eq,eq]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left
      (ho n (by omega) (show Fin.castLE hj' x < Fin.castLE hj' y from hxy)) hp) _
  · intro i b a ha hle
    rw [eq,loss_identity h] at hle
    have hli : loss n b a ≤ tailLoss (qn n) (p i) :=
      le_of_mul_le_mul_left (by linarith only [hle]) hp
    have hi : tailLoss (qn n) (p i) ≤ c :=
      Stable.many_below (by omega) hj hm hc (hl n (by omega)) hs (ho n (by omega))
        (Fin.castLE hj' i) i.isLt
    obtain ⟨rfl,e⟩ := Stable.bounded_window (by omega) (by unfold m at hm;omega) ha
      (hli.trans hi)
    obtain ⟨r,er⟩ := realize h (by omega : m ≤ n) ha (fun _ hi => e _ (by unfold m at hi;omega))
    obtain ⟨z,rfl⟩ := hs r
    rw [matches_loss er,tail_formula h (by omega)] at hli
    have hz : z ≤ Fin.castLE hj' i := (ho n (by omega)).le_iff_le.mp hli
    have hv : z.val ≤ i.val := hz
    exact ⟨⟨z.val,by omega⟩,hv,er⟩

#print axioms Stable.distinct_poly
#print axioms stable_ranks
end A403325
end
