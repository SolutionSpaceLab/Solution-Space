import A403329CofiniteCentralLattice
import A403329CofiniteCentralSeparation

/-! A lower bound on the location of the center, used to pass from a distance
in scale units to a distance relative to the target. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {n R : ℕ}

private theorem total_bound (hw : StrictMono w) (hn : 1 ≤ n) :
    total w n ≤ ((n:ℝ)-1) * B w n := by
  cases n with
  | zero => omega
  | succ k =>
    rw [total,sum_range_succ',b_zero,add_zero,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    simpa [nsmul_eq_mul] using sum_le_card_nsmul (range k) (fun i => b w (i+1)) (B w (k+1))
      (fun i hi => (b_strict hw).monotone (by have := mem_range.mp hi; omega))

theorem center_span (hw : StrictMono w) (hn : 1 ≤ n) :
    ((n:ℝ)-1) * B w n ≤ 2*center w n := by
  induction n, hn using Nat.le_induction with
  | base => simp [center,anchor,base]
  | succ k hk ih =>
    rw [show B w (k+1) = b w k by simp [B],Nat.cast_add,Nat.cast_one]
    linarith only [ih, total_bound hw hk, total_avg w hk,center_step w hk]

theorem center_variance (hw : StrictMono w) (hn : 1 ≤ n) :
    (n:ℝ) * T w n ^ 2 ≤ 2*center w n * B w n := by
  induction n, hn using Nat.le_induction with
  | base => simp [T,avg,total,B]
  | succ k hk ih =>
    have hd : T w k^2 + (k:ℝ)*(b w k - avg w k)^2 ≤
        b w k * ((k:ℝ)*(b w k - avg w k)) := by
      rw [show (b w k - avg w k)^2 = (avg w k - b w k)^2 by ring, ← T_shift w hk]
      have he : (k:ℝ)*(b w k-avg w k) = ∑ i ∈ range k, (b w k - b w i) := by
        rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_sub,total_avg w hk]
        rfl
      rw [he,mul_sum]
      refine sum_le_sum fun i hi => ?_
      have h := (b_strict hw).monotone (mem_range.mp hi).le
      nlinarith only [mul_nonneg (b_nonneg hw i) (sub_nonneg.mpr h)]
    have hc : 0 ≤ 2*center w k :=
      le_trans (by have h : (1:ℝ) ≤ k := by exact_mod_cast hk
                   exact mul_nonneg (sub_nonneg.mpr h) (b_nonneg hw _)) (center_span hw hk)
    have hB : B w k ≤ b w k := (b_strict hw).monotone (Nat.sub_le _ _)
    have hT : ((k:ℝ)+1)*T w (k+1)^2 =
        (k:ℝ)*T w k^2 + (T w k^2 + (k:ℝ)*(b w k-avg w k)^2) := by
      rw [T_step w hk]
      field_simp
      ring
    rw [Nat.cast_add,Nat.cast_one,show B w (k+1) = b w k by simp [B],hT]
    linarith only [ih,hd,mul_le_mul_of_nonneg_left hB hc,
      congrArg (fun x => x * b w k) (center_step w hk)]

theorem center_size (hw : StrictMono w) (hn : 2 ≤ n) :
    ((n:ℝ)-1) * T w n ≤ 2*center w n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h := center_span hw (by omega : 1 ≤ n)
  rcases le_total (T w n) (B w n) with hb|hb
  · exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hn')).trans h
  have hB := B_unit hw hn
  have hc : 0 ≤ 2*center w n := (mul_nonneg (sub_nonneg.mpr hn') (by positivity)).trans h
  apply le_of_mul_le_mul_right _ (T_pos hw hn)
  linarith only [center_variance hw (by omega : 1 ≤ n),
    mul_le_mul_of_nonneg_left hb hc,sq_nonneg (T w n)]

theorem relative_scale (hw : StrictMono w) (R : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∃ N ≥ 2, ∀ n ≥ N, ∀ d : ℝ, Central w R n d → a*scale w n ≤ d := by
  let a := (1/2-radius R)/2
  have ha : 0 < a := half_pos (sub_pos.mpr (radius_ok R).2)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(2*a))
  refine ⟨a,ha,N+2,by omega,fun n hn d hd => ?_⟩
  have h : 1/(2*a) < (n:ℝ) := hN.trans_le (by exact_mod_cast (show N < n by omega).le)
  rw [div_lt_iff₀ (by positivity)] at h
  have hl := (abs_le.mp hd).1
  unfold scale at hl ⊢
  have hu := mul_le_mul_of_nonneg_right h.le (T_nn w n)
  unfold a at hu ⊢
  linarith only [hu,hl,center_size hw (by omega : 2 ≤ n)]

#print axioms center_size
#print axioms relative_scale
end A403329Cofinite