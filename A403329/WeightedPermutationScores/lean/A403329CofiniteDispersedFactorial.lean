import A403329CofiniteDispersedEnergy

/-! Cost of allowing repetitions in the two nonnegative sums. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n k : ℕ} {γ τ p : ℝ}

theorem pow_le_three_factorial (n : ℕ) :
    (n:ℝ)^n ≤ 3^n * n.factorial := by
  have he : Real.exp 1 ≤ 3 := by
    apply (Real.exp_bound' zero_le_one le_rfl (n := 2) (by decide)).trans
    norm_num [sum_range_succ, Nat.factorial]
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_iff₀ hf).mp
  apply (Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n).trans
  simpa only [← Real.exp_nat_mul, mul_one] using
    pow_le_pow_left₀ (Real.exp_pos 1).le he n

theorem residual_factorials (hγ : 0 < γ) (hτ : 0 < τ)
    (hk : k ≤ n) (hsize : γ*n ≤ (k:ℝ)) :
    (n:ℝ)^(n-k) * (2*τ*(n:ℝ)^2)^k ≤
      (3^n * (6*τ/γ)^k) * (n.factorial * (k.factorial:ℝ)) := by
  have h : 2*τ*n ≤ 2*τ/γ*k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith only [mul_le_mul_of_nonneg_left hsize hτ.le]
  calc
    _ = (n:ℝ)^n * (2*τ*n)^k := by
      rw [show 2*τ*(n:ℝ)^2 = n*(2*τ*n) by ring, mul_pow, ← mul_assoc,
        ← pow_add, Nat.sub_add_cancel hk]
    _ ≤ (3^n * n.factorial) * (2*τ/γ*k)^k :=
      mul_le_mul (pow_le_three_factorial n) (pow_le_pow_left₀ (by positivity) h k)
        (by positivity) (by positivity)
    _ ≤ (3^n * n.factorial) * ((2*τ/γ)^k * (3^k * k.factorial)) := by
      rw [mul_pow (2*τ/γ)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_three_factorial k) (by positivity)) (by positivity)
    _ = _ := by
      rw [show 6*τ/γ = (2*τ/γ)*3 by ring, mul_pow (2*τ/γ)]
      ring

theorem cancel_sym_factorials (hγ : 0 < γ) (hτ : 0 < τ)
    (hk : k ≤ n) (hsize : γ*n ≤ (k:ℝ))
    (h : (k.factorial * (p * n.factorial))^2 ≤
      n.factorial * (k.factorial * ((n:ℝ)^(n-k) * (2*τ*(n:ℝ)^2)^k))) :
    p^2 ≤ 3^n * (6*τ/γ)^k := by
  have hn' : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hk' : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply le_of_mul_le_mul_right _ (show 0 < (n.factorial * (k.factorial:ℝ))^2 by positivity)
  calc
    _ = (k.factorial * (p * n.factorial))^2 := by ring
    _ ≤ _ := h
    _ ≤ n.factorial * (k.factorial *
        ((3^n * (6*τ/γ)^k) * (n.factorial * (k.factorial:ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (residual_factorials hγ hτ hk hsize) hk'.le) hn'.le
    _ = _ := by ring

#print axioms pow_le_three_factorial
#print axioms residual_factorials
#print axioms cancel_sym_factorials
end A403329Cofinite
