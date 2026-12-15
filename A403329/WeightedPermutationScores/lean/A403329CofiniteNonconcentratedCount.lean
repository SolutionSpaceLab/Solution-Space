import A403329CofiniteNonconcentratedCode

/-! Split the two variable costs equally. All remaining factors are independent of n. -/
noncomputable section
open Real
namespace A403329Cofinite
namespace MultiArc
variable {a x : ℝ} {n g q J R p k : ℕ}

theorem large_power (ha : 0 < a) (x : ℝ) (m : ℕ) :
    ∃ p ≥ m, x ≤ exp (a/8)^p := by
  have he := one_lt_exp_iff.mpr (by positivity : 0 < a/8)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x he
  exact ⟨max m k,le_max_left _ _,hk.le.trans (pow_le_pow_right₀ he.le (le_max_right _ _))⟩

private theorem charge (ha : 0 < a) (hx : 0 ≤ x) (hc : x ≤ exp (a/8)^p)
    (hk : p*k ≤ n) : x^k ≤ exp (a*n/8) := by
  apply (pow_le_pow_left₀ hx hc k).trans
  rw [← pow_mul, show a*n/8 = n*(a/8) by ring, exp_nat_mul]
  exact pow_le_pow_right₀ (one_lt_exp_iff.mpr (by positivity)).le hk

theorem exception_cost (ha : 0 < a) (hq : 1 ≤ q)
    (hg : 8*(R:ℝ) ≤ exp (a/8)^g) (n : ℕ) :
    (↑(8*R^q : ℕ):ℝ)^(n/g/q) ≤ exp (a*n/8) := by
  have hD : (↑(8*R^q : ℕ):ℝ) ≤ exp (a/8)^(g*q) := by
    push_cast
    have he : (8:ℝ) ≤ 8^q := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hq
    rw [pow_mul]
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hg q)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right he (by positivity)
  apply charge ha (by positivity) hD
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans (Nat.mul_div_le _ _)

def overhead (C q J D : ℕ) := (2*D*C) * q * D^J * (J+1)

theorem code_count (ha : 0 < a) (hq : 1 ≤ q)
    (hg : 8*(R:ℝ) ≤ exp (a/8)^g) (hj : (J:ℝ)+1 ≤ exp (a/8)^q) (C n : ℕ) :
    (Fintype.card (Code n g q J (8*R^q) C) : ℝ) ≤
      (overhead C q J (8*R^q) : ℝ) * exp (a*n/4) := by
  have ht := charge ha (by positivity) hj (Nat.mul_div_le n q)
  have hd := exception_cost ha hq hg n
  rw [code_card,pow_succ]
  calc
    _ = (overhead C q J (8*R^q) : ℝ) *
        (((J:ℝ)+1)^(n/q) * (↑(8*R^q : ℕ):ℝ)^(n/g/q)) := by
          unfold overhead
          push_cast
          ring
    _ ≤ (overhead C q J (8*R^q) : ℝ) * (exp (a*n/8) * exp (a*n/8)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ht hd (by positivity) (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by rw [← exp_add,show a*n/8 + a*n/8 = a*n/4 by ring]

theorem code_count_half (ha : 0 < a) (hq : 1 ≤ q)
    (hg : 8*(R:ℝ) ≤ exp (a/8)^g) (hj : (J:ℝ)+1 ≤ exp (a/8)^q) (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (Fintype.card (Code n g q J (8*R^q) C) : ℝ) ≤ exp (a*n/2) := by
  have he := one_lt_exp_iff.mpr (by positivity : 0 < a/4)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (overhead C q J (8*R^q) : ℝ) he
  refine ⟨N,fun n hn => (code_count ha hq hg hj C n).trans ?_⟩
  have h := hN.le.trans (pow_le_pow_right₀ he.le hn)
  rw [← exp_nat_mul,show n*(a/4) = a*n/4 by ring] at h
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
  rw [← exp_add, show a*n/4 + a*n/4 = a*n/2 by ring]

end MultiArc
#print axioms MultiArc.large_power
#print axioms MultiArc.exception_cost
#print axioms MultiArc.code_count
#print axioms MultiArc.code_count_half
end A403329Cofinite
