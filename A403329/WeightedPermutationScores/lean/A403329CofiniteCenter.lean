import A403329CofiniteArithmetic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace A403329Cofinite
open Finset
variable {w : Weight} {n R : ℕ}

def Ratio (w : Weight) (R : ℕ) : Prop :=
  2 ≤ R ∧ ∀ i, 1 ≤ i → base w (i+1) ≤ (R : ℤ) * base w i

def b (w : Weight) (i : ℕ) : ℝ := base w i
def total (w : Weight) (n : ℕ) := ∑ i ∈ range n, b w i
def avg (w : Weight) (n : ℕ) := total w n / n
def T (w : Weight) (n : ℕ) := Real.sqrt (∑ i ∈ range n, (b w i - avg w n)^2)
def scale (w : Weight) (n : ℕ) := (n : ℝ) * T w n
def center (w : Weight) (n : ℕ) : ℝ :=
  (anchor w n : ℝ) - ((n : ℝ)-1)/2 * total w n
def J (R : ℕ) : ℝ := 2*(1+2*(R : ℝ))
def radius (R : ℕ) := J R / (2*(1+J R))
def Central (w : Weight) (R n : ℕ) (d : ℝ) :=
  |d - center w n| ≤ radius R * scale w n

theorem b_strict (hw : StrictMono w) : StrictMono (b w) := by
  intro i j hij
  exact Int.cast_lt.mpr (sub_lt_sub_right (hw hij) _)

@[simp] theorem b_zero (w : Weight) : b w 0 = 0 := by simp [b, base]

theorem b_nonneg (hw : StrictMono w) (i : ℕ) : 0 ≤ b w i := by
  simpa using (b_strict hw).monotone (Nat.zero_le i)

theorem b_bound (hr : Ratio w R) (hi : 1 ≤ n) : b w (n+1) ≤ R * b w n := by
  unfold b
  exact_mod_cast hr.2 n hi

theorem total_avg (w : Weight) (hn : 0 < n) : (n : ℝ)*avg w n = total w n :=
  mul_div_cancel₀ _ (by positivity)

theorem avg_nonneg (hw : StrictMono w) (n : ℕ) : 0 ≤ avg w n :=
  div_nonneg (sum_nonneg fun i _ => b_nonneg hw i) (Nat.cast_nonneg _)

theorem avg_le (hw : StrictMono w) (hn : 0 < n) : avg w n ≤ b w (n-1) := by
  rw [avg, div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm]
  simpa [total, nsmul_eq_mul] using sum_le_card_nsmul (range n) (b w) (b w (n-1))
    (fun i hi => (b_strict hw).monotone (by have := mem_range.mp hi; omega))

theorem center_step (w : Weight) (hn : 0 < n) :
    center w (n+1) - center w n = (n : ℝ)/2 * (b w n - avg w n) := by
  have he : (anchor w (n+1) : ℝ) = (anchor w n : ℝ) + (n:ℝ) * b w n := by
    simp [anchor, sum_range_succ, b]
  have ht : total w (n+1) = total w n + b w n := sum_range_succ _ _
  rw [center, center, he, ht, Nat.cast_add, Nat.cast_one]
  linarith only [total_avg w hn]

theorem T_nn (w : Weight) (n : ℕ) : 0 ≤ T w n := Real.sqrt_nonneg _
theorem T_sq (w : Weight) (n : ℕ) :
    T w n ^ 2 = ∑ i ∈ range n, (b w i - avg w n)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem T_shift (w : Weight) (hn : 0 < n) (x : ℝ) :
    ∑ i ∈ range n, (b w i - x)^2 = T w n ^ 2 + n * (avg w n - x)^2 := by
  have e : ∑ i ∈ range n, (b w i - avg w n) = 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, total_avg w hn]
    exact sub_self _
  have iden (y : ℝ) : (y-x)^2 = (y-avg w n)^2 +
      (y-avg w n)*(2*(avg w n-x)) + (avg w n-x)^2 := by ring
  conv_lhs => arg 2; ext i; rw [iden]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, e, zero_mul, add_zero, sum_const,
    card_range, nsmul_eq_mul, T_sq]

theorem T_step (w : Weight) (hn : 0 < n) :
    T w (n+1)^2 = T w n^2 + (n:ℝ)/(n+1) * (b w n - avg w n)^2 := by
  rw [T_sq, sum_range_succ, T_shift w hn]
  have e : avg w (n+1) = ((n:ℝ)*avg w n + b w n) / (n+1) := by
    rw [total_avg w hn, avg, total, sum_range_succ, Nat.cast_add, Nat.cast_one]
    rfl
  rw [e]
  field_simp
  ring

theorem T_deviation (w : Weight) {i : ℕ} (hi : i < n) : |b w i - avg w n| ≤ T w n := by
  apply abs_le_of_sq_le_sq _ (T_nn _ _)
  rw [T_sq]
  exact single_le_sum (f := fun i => (b w i - avg w n)^2) (fun j _ => sq_nonneg _)
    (mem_range.mpr hi)

theorem T_lower (w : Weight) (hn : 2 ≤ n) : b w (n-1) ^ 2 ≤ 2 * T w n ^ 2 := by
  let f := fun i => (b w i - avg w n)^2
  have hs : ({0,n-1} : Finset ℕ) ⊆ range n := by
    intro i hi
    simp at hi ⊢
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => sq_nonneg _)
  rw [sum_pair (by omega : (0:ℕ) ≠ n-1)] at h
  unfold f at h
  rw [b_zero, ← T_sq] at h
  nlinarith only [h, sq_nonneg (b w (n-1) - 2 * avg w n)]

theorem T_upper (hw : StrictMono w) (hn : 0 < n) : T w n^2 ≤ n * b w (n-1)^2 := by
  have he := T_shift w hn 0
  simp only [sub_zero] at he
  have h : ∑ i ∈ range n, b w i ^ 2 ≤ n * b w (n-1) ^ 2 := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range n) (fun i => b w i ^ 2)
      (b w (n-1)^2) (fun i hi => pow_le_pow_left₀ (b_nonneg hw i)
      ((b_strict hw).monotone (by have := mem_range.mp hi; omega)) 2)
  linarith only [he,h,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (avg w n))]

theorem T_pos (hw : StrictMono w) (hn : 2 ≤ n) : 0 < T w n := by
  have hb := b_strict hw (show 0 < n-1 by omega)
  rw [b_zero] at hb
  nlinarith [T_lower w hn, T_nn w n]

theorem scale_pos (hw : StrictMono w) (hn : 2 ≤ n) : 0 < scale w n :=
  mul_pos (by positivity) (T_pos hw hn)

theorem jump (hw : StrictMono w) (hn : 2 ≤ n) :
    center w (n+1) - center w n ≤ scale w (n+1)/2 := by
  have ha := (avg_le hw (by omega : 0 < n)).trans ((b_strict hw).monotone (Nat.sub_le n 1))
  have ht : (n:ℝ) * (b w n - avg w n) ≤ scale w (n+1) := by
    apply (sq_le_sq₀ (mul_nonneg (by positivity) (sub_nonneg.mpr ha))
      (scale_pos hw (by omega : 2 ≤ n+1)).le).mp
    rw [scale, mul_pow, mul_pow, T_step w (by omega), Nat.cast_add, Nat.cast_one]
    have he : ((n:ℝ)+1)^2 * ((n:ℝ)/(n+1)) = ((n:ℝ)+1)*n := by field_simp; ring
    rw [mul_add, ← mul_assoc _ (_/_), he]
    nlinarith only [mul_nonneg (sq_nonneg ((n:ℝ)+1)) (sq_nonneg (T w n)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (b w n - avg w n))]
  rw [center_step w (by omega)]
  linarith

theorem scale_growth (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n) :
    scale w (n+1) ≤ J R * scale w n := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht := T_nn w n
  have hb := b_nonneg hw n
  have he : b w n ≤ R * (2 * T w n) := by
    have h := b_bound hr (show 1 ≤ n-1 by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sq_le_sq₀ (b_nonneg hw _) (by positivity)).mp (by nlinarith [T_lower w hn])
  have hu : T w (n+1) ≤ T w n + b w n := by
    apply (sq_le_sq₀ (T_nn _ _) (by positivity)).mp
    rw [T_step w (by omega)]
    have ha := (avg_le hw (by omega : 0 < n)).trans ((b_strict hw).monotone (Nat.sub_le n 1))
    have hf : (n:ℝ)/(n+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith only [avg_nonneg hw n, ha, mul_nonneg ht hb,
      mul_le_mul_of_nonneg_right hf (sq_nonneg (b w n - avg w n))]
  rw [scale, scale, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (2*(n:ℝ)) * (T w n + R * (2 * T w n)) :=
      mul_le_mul (by linarith) (hu.trans (by linarith)) (T_nn _ _) (by positivity)
    _ = _ := by unfold J; ring

theorem radius_ok (R : ℕ) : 0 < radius R ∧ radius R < 1/2 := by
  have : 0 < J R := by unfold J; positivity
  unfold radius
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem overlap (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n) :
    center w (n+1) - radius R * scale w (n+1) ≤ center w n + radius R * scale w n := by
  have hj : 0 < J R := by unfold J; positivity
  have h : scale w (n+1)/2 ≤ radius R * (scale w n + scale w (n+1)) := by
    rw [radius, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith only [scale_growth hw hr hn]
  linarith only [h, jump hw hn]

theorem center_grows (hw : StrictMono w) (hn : 1 ≤ n) :
    (n:ℝ)-1 ≤ 2*center w n := by
  induction n, hn using Nat.le_induction with
  | base => simp [center, anchor, base]
  | succ n hn ih =>
    have he : b w (n-1) + 1 ≤ b w n := by
      have hs := hw (show n-1 < n by omega)
      unfold b
      exact_mod_cast (show base w (n-1) + 1 ≤ base w n by unfold base; omega)
    have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have ha : 1 ≤ b w n - avg w n := by linarith [avg_le hw hn]
    push_cast
    linarith only [center_step w hn, ih, one_le_mul_of_one_le_of_one_le h1 ha]

def threshold (w : Weight) (R N : ℕ) : ℕ := ⌈center w N - radius R * scale w N⌉₊

theorem chain (hw : StrictMono w) (hr : Ratio w R) {N : ℕ} (hN : 2 ≤ N)
    {d : ℕ} (hd : threshold w R N ≤ d) : ∃ n ≥ N, Central w R n d := by
  classical
  have he : ∃ n, N ≤ n ∧ (d:ℝ) ≤ center w n + radius R * scale w n := by
    let m := N+2*d
    have hm : 2 ≤ m := by unfold m; omega
    have h : (2:ℝ) * d + 1 ≤ m := by exact_mod_cast (show 2*d+1 ≤ m by unfold m; omega)
    refine ⟨m, by unfold m; omega, ?_⟩
    linarith only [h, center_grows hw (by omega : 1 ≤ m),
      mul_pos (radius_ok R).1 (scale_pos hw hm)]
  obtain ⟨hl,hu⟩ := Nat.find_spec he
  refine ⟨Nat.find he,hl,abs_le.mpr ⟨?_,by linarith only [hu]⟩⟩
  rcases Nat.eq_or_lt_of_le hl with eq|lt
  · rw [← eq]
    linarith only [Nat.ceil_le.mp hd]
  have h := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  have prev := lt_of_not_ge (fun h' => h ⟨by omega,h'⟩)
  have ov := overlap hw hr (by omega : 2 ≤ Nat.find he - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)] at ov
  linarith only [ov,prev]

end A403329Cofinite
