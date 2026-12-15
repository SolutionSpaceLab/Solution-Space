import A403329CofiniteLocal
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace A403329Cofinite
open Finset Filter A403329
variable {w : Weight} {R n : ℕ}

theorem exponential (_hw : StrictMono w) (hr : Ratio w R) (hn : 1 ≤ n) :
    b w n ≤ b w 1 * (R:ℝ)^(n-1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    apply (b_bound hr hn).trans
    apply (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg R)).trans_eq
    rw [Nat.add_sub_cancel, show (R:ℝ)^n = R^(n-1) * (R:ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hn]]
    ring

theorem scale_bound (hw : StrictMono w) (hn : 2 ≤ n) :
    scale w n ≤ (n:ℝ)^2 * b w (n-1) := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h := T_upper hw (by omega : 0 < n)
  have hb := b_nonneg hw (n-1)
  have he : T w n ≤ n * b w (n-1) := by
    apply (sq_le_sq₀ (T_nn _ _) (by positivity)).mp
    rw [mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  rw [scale, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem score_bound (hw : StrictMono w) {x : Row} (hx : IsPerm n x) :
    (score w n x : ℝ) ≤ (n:ℝ)^2 * b w (n-1) := by
  rw [reverse_score w hx, Int.cast_sub, anchor, dot, Int.cast_sum, Int.cast_sum]
  push_cast
  have hd : 0 ≤ ∑ j ∈ range n, (sigma n x j : ℝ) * b w j :=
    sum_nonneg fun i _ => mul_nonneg (by positivity) (b_nonneg hw i)
  apply (sub_le_self _ hd).trans
  have h := sum_le_card_nsmul (range n) (fun j => (j:ℝ)*b w j) (n*b w (n-1))
    (fun i hi => by
      have := mem_range.mp hi
      exact mul_le_mul (Nat.cast_le.mpr this.le) ((b_strict hw).monotone (by omega))
        (b_nonneg hw _) (by positivity))
  simpa [nsmul_eq_mul, sq, mul_assoc] using h

theorem coarse (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n) :
    (n:ℝ)^2 * b w (n-1) ≤ b w 1 * (4*(R:ℝ))^n := by
  have hR : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by have := hr.1; omega)
  have h2 : (n:ℝ) ≤ 2^n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  calc
    _ ≤ ((2:ℝ)^n)^2 * (b w 1 * (R:ℝ)^n) := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _)
        ((exponential hw hr (by omega : 1 ≤ n-1)).trans ?_) (b_nonneg hw _) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (b_nonneg hw 1)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]; norm_num; ring

/-- A finite length eventually beats any prescribed multiple of d^p.
Monotonicity then gives the same statement at every larger length. -/
def Superpoly (w : Weight) : Prop :=
  ∀ p M : ℕ, ∃ F : ℕ, ∀ d : ℕ, F ≤ d → ∃ k, ∀ n, k ≤ n → M*d^p < mass w n d

theorem growth {N : ℕ} (hw : StrictMono w) (hr : Ratio w R) (hN : 2 ≤ N)
    (hc : CountBound w R N) : Superpoly w := by
  intro p M
  let A := 4 * (R:ℝ)
  let K := 2 * (M:ℝ) * b w 1 ^ (p+1) + 1
  have hb := b_nonneg hw 1
  have hk : 0 < K := by unfold K; positivity
  have h := (Real.summable_pow_div_factorial (A^(p+1))).tendsto_atTop_zero
  obtain ⟨l,hl⟩ := eventually_atTop.mp
    (h.eventually (eventually_lt_nhds (div_pos (lower_pos R) hk)))
  refine ⟨threshold w R (N+l),fun d hd => ?_⟩
  obtain ⟨n,hn,hi⟩ := chain hw hr (by omega : 2 ≤ N+l) hd
  have hn2 : 2 ≤ n := by omega
  have hs := scale_pos hw hn2
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hm := hc n (by omega) d (by rwa [Int.cast_natCast])
  have hpos : (0:ℝ) < mass w n d :=
    lt_of_lt_of_le (div_pos (mul_pos (lower_pos R) hfac) (by positivity)) hm
  obtain ⟨x,hx,ex⟩ := mass_pos.mp (by exact_mod_cast hpos : 0 < mass w n d)
  have hco := coarse hw hr hn2
  have hd' : (d:ℝ) ≤ b w 1 * A^n := by
    have hd' := (score_bound hw hx).trans hco
    rwa [ex, Int.cast_natCast] at hd'
  have he : scale w n ≤ b w 1 * A^n := (scale_bound hw hn2).trans hco
  have ht : (A^(p+1))^n / (n.factorial:ℝ) < lower (radius R)/K := hl n (by omega)
  rw [div_lt_div_iff₀ hfac hk] at ht
  have hA : 0 ≤ A := by unfold A; positivity
  have hu : (M:ℝ) * d^p < (mass w n d:ℝ) := by
    apply lt_of_lt_of_le _ hm
    rw [lt_div_iff₀ (by positivity)]
    calc
      _ ≤ (M:ℝ) * (b w 1 * A^n)^p * (2*(b w 1*A^n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _)
          (by positivity)) (by linarith only [he]) (by positivity) (by positivity)
      _ = (A^(p+1))^n * (2*(M:ℝ)* b w 1^(p+1)) := by
        rw [← pow_mul, Nat.mul_comm (p+1) n, pow_mul, pow_succ, pow_succ]
        ring
      _ ≤ (A^(p+1))^n * K := mul_le_mul_of_nonneg_left (by unfold K; linarith) (by positivity)
      _ < _ := ht
  exact ⟨n,fun k hnk => lt_of_lt_of_le (by exact_mod_cast hu : M*d^p < mass w n d)
    (mass_mono w d hnk)⟩

theorem theoremA_growth (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (analytic : AnalyticInput w R) : Superpoly w := by
  obtain ⟨j,hj,c,hc⟩ := (primitive_iff hw).mp hp
  obtain ⟨f,h6,h7⟩ := analytic hw hr j hj c hc
  obtain ⟨N,hN,hb⟩ := bound_exists hw h6 h7 R
  exact growth hw hr hN hb

end A403329Cofinite
