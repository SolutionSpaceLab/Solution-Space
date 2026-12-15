import A403329CofiniteSpectra

namespace A403329Cofinite.Blocks
open Finset

theorem h_upper_step (r : ℕ) (hr : h r ≤ ((p r:ℤ)+1)^6) :
    h (r+1) ≤ ((last r:ℤ)+1)^6 := by
  have hn : ((p r:ℤ)+1)^2 ≤ (last r:ℤ)+1 := by
    unfold last len
    push_cast
    linarith only [sq_nonneg ((p r:ℤ)+1), Int.natCast_nonneg (p r)]
  have hf : f (last r) + last r ≤ ((last r:ℤ)+1)^3 := by
    linarith only [cubic (last r),sq_nonneg (last r:ℤ),Int.natCast_nonneg (last r),
      pow_nonneg (Int.natCast_nonneg (last r)) 3]
  have hh : h r ≤ ((last r:ℤ)+1)^3 := by
    exact hr.trans (by rw [show 6 = 2*3 by decide,pow_mul];exact pow_le_pow_left₀ (by positivity) hn 3)
  rw [h, show 6 = 3+3 by decide, pow_add]
  exact mul_le_mul hh hf (by have := (jump_facts r).2.1; have := f_ge r; omega) (by positivity)

theorem h_upper (r : ℕ) : h r ≤ ((p r:ℤ)+1)^6 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [next]
    exact (h_upper_step r ih).trans (pow_le_pow_left₀ (by positivity) (by omega) 6)

theorem delta_upper (bad : Bool) (i : ℕ) : delta bad i ≤ ((i:ℤ)+1)^6 := by
  obtain ⟨hl,hu⟩ := in_round i
  by_cases h : i = last (roundOf i)
  · have he := (jump_bounds bad (roundOf i)).2.trans (h_upper_step _ (h_upper _))
    have eq : delta bad i = jumpAt bad (roundOf i) := by simp only [delta,if_pos h]
    rw [eq]
    exact he.trans (pow_le_pow_left₀ (by positivity) (by omega) 6)
  rw [ordinary bad hl (by omega)]
  exact (h_upper _).trans (pow_le_pow_left₀ (by positivity) (by omega) 6)

theorem weight_bounds (bad : Bool) (n : ℕ) :
    (n:ℤ) ≤ weights bad n ∧ weights bad n ≤ ((n:ℤ)+1)^7 := by
  have hl : ∑ _i ∈ range n, (1:ℤ) ≤ weights bad n :=
    sum_le_sum fun i _ => Int.add_one_le_of_lt (delta_pos bad (i+1))
  have hu := sum_le_card_nsmul (range n) (fun i => delta bad (i+1)) (((n:ℤ)+1)^6)
    (fun i hi => (delta_upper _ _).trans (pow_le_pow_left₀ (by positivity)
      (by have := mem_range.mp hi; omega) 6))
  simp only [card_range,nsmul_eq_mul, sum_const,mul_one] at hl hu
  exact ⟨hl,hu.trans (by rw [pow_succ' ((n:ℤ)+1) 6]; exact mul_le_mul_of_nonneg_right (by omega) (by positivity))⟩

theorem unbounded (bad : Bool) (r : ℕ) :
    ∃ i ≥ 1, (r:ℤ) * weights bad i < weights bad (i+1) := by
  let i := p r + len r
  have hn : i+1 = last r := rfl
  have hi : 1 ≤ i := by unfold i; have := len_ge r; omega
  have hu : weights bad i ≤ (i:ℤ)*h r := by
    simpa [weights,nsmul_eq_mul] using
      sum_le_card_nsmul (range i) (fun j => delta bad (j+1)) (h r)
        (fun j hj => before_jump bad r _ (by have := mem_range.mp hj; omega))
  have hj : (r:ℤ)*i ≤ f (len r) := by
    apply le_trans _ (jump_facts r).1
    exact mul_le_mul (by have := p_ge r; omega) (by omega) (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_right hj (h_pos r).le
  have ha := (jump_bounds bad r).1
  unfold smallJump at ha
  have hp : 0 < weights bad i := (show (0:ℤ) < i by omega).trans_le (weight_bounds _ _).1
  refine ⟨i,hi,?_⟩
  rw [weights_step,hn,delta_at]
  linarith only [mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg r),he,ha,hp]

theorem delta_le (i : ℕ) : delta false i ≤ delta true i := by
  simp only [delta]
  split
  · exact (jump_lt _).le
  exact le_rfl

/-- Arbitrary integral accuracy K for both ratios. -/
def Close (x y : Weight) := ∀ K : ℕ, ∃ N : ℕ, ∀ i ≥ N,
    0 < x i ∧ x i ≤ y i ∧ (K:ℤ)*(y i - x i) ≤ x i

theorem close_delta : Close (delta false) (delta true) := by
  intro K
  refine ⟨p K,fun i hi => ⟨delta_pos _ _,delta_le i,?_⟩⟩
  obtain ⟨hl,hu⟩ := in_round i
  have hk : K ≤ roundOf i := by
    by_contra! h
    have := p_mono.monotone (show roundOf i+1 ≤ K from h)
    rw [next] at this
    omega
  by_cases he : i = last (roundOf i)
  · have eq (bad : Bool) : delta bad i = jumpAt bad (roundOf i) := by simp only [delta,if_pos he]
    rw [eq,eq]
    change (K:ℤ)*(h (roundOf i+1)-smallJump (roundOf i)) ≤ smallJump (roundOf i)
    exact (mul_le_mul_of_nonneg_right (by have := p_ge (roundOf i);omega)
      (sub_nonneg.mpr (jump_lt _).le)).trans (jump_diff _).le
  rw [ordinary _ hl (by omega),ordinary _ hl (by omega),sub_self,mul_zero]
  exact (h_pos _).le

theorem weights_le (i : ℕ) : weights false i ≤ weights true i :=
  sum_le_sum fun j _ => delta_le (j+1)

theorem close_weights : Close (weights false) (weights true) := by
  intro K
  obtain ⟨N,hN⟩ := close_delta (2*K)
  let B := (2*(K:ℤ))*(weights true N - weights false N)
  refine ⟨N+B.toNat+1,fun i hi => ?_⟩
  have hu := (weight_bounds false i).1
  refine ⟨by omega,weights_le i,?_⟩
  have he : 2*(K:ℤ)*(weights true i - weights false i) ≤ B + weights false i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ i by omega)
    have hsum : ∑ j ∈ range m, 2*(K:ℤ)*(delta true (N+j+1) - delta false (N+j+1)) ≤
        ∑ j ∈ range m, delta false (N+j+1) := by
      refine sum_le_sum fun j _ => ?_
      simpa using (hN (N+j+1) (by omega)).2.2
    rw [← mul_sum, sum_sub_distrib] at hsum
    have hg := (weight_bounds false N).1
    unfold B weights at *
    rw [sum_range_add, sum_range_add]
    linarith only [hsum,hg,Int.natCast_nonneg N]
  have hb : B ≤ weights false i := by omega
  linarith only [he,hb]

theorem close_steps : Close (step (weights false)) (step (weights true)) := by
  intro K
  obtain ⟨N,hN⟩ := close_delta K
  exact ⟨N+1,fun i hi => by
    rw [delta_eq_step _ (by omega),delta_eq_step _ (by omega)]
    exact hN _ (by omega)⟩

def Regular (w : Weight) : Prop :=
  w 0 = 0 ∧ step w 1 = 1 ∧ (∀ i j, 1 ≤ i → i ≤ j → step w i ≤ step w j) ∧
  (∀ M : ℕ, ∃ N : ℕ, ∀ i ≥ N, (M:ℤ) < step w i) ∧
  (∀ n : ℕ, (n:ℤ) ≤ w n ∧ w n ≤ ((n:ℤ)+1)^7) ∧
  (∀ R : ℕ, ∃ i ≥ 1, (R:ℤ)*w i < w (i+1))

theorem regular (bad : Bool) : Regular (weights bad) := by
  refine ⟨by simp [weights],?_,?_,?_,weight_bounds bad,unbounded bad⟩
  · rw [delta_eq_step _ (by decide),ordinary bad (r := 0) (by decide) (by decide)]
    rfl
  · intro i j hi hij
    rw [delta_eq_step _ hi,delta_eq_step _ (by omega)]
    exact delta_mono bad hij
  intro M
  refine ⟨p M+1, fun i hi => ?_⟩
  rw [delta_eq_step _ (by omega)]
  exact delta_large bad M _ (by omega)

end A403329Cofinite.Blocks

namespace A403329Cofinite
open Blocks

theorem theoremD :
    ∃ x y : Weight, StrictMono x ∧ StrictMono y ∧ Regular x ∧ Regular y ∧
      Close x y ∧ Close (step x) (step y) ∧ (∀ d : ℕ, Present x d) ∧
      (∀ L : ℕ, ∃ a : ℕ, L ≤ a ∧ ∀ d : ℕ, a ≤ d → d < a+L → ¬ Present y d) :=
  ⟨weights false,weights true,increasing _,increasing _,regular _,regular _,
    close_weights,close_steps,all_scores,long_gaps⟩

#print axioms theoremD
end A403329Cofinite
