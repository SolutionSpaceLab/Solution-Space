import A403329CofiniteCentralSeparation

/-! A fourth-power interpolation bound for each outer layer. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ} {w : Weight} {K M V p ε : ℝ}

theorem aspect (hw : StrictMono w) (hn : 2 ≤ n) :
    0 < T w n / B w n ∧ (T w n / B w n)^2 ≤ n := by
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn)
  refine ⟨div_pos (T_pos hw hn) hB,?_⟩
  rw [div_pow,div_le_iff₀ (by positivity)]
  exact T_upper hw (by omega)

private theorem layer_exponent (m : ℕ) (hK : 4 ≤ K) :
    (K^m * 2^m)^4 * ((m:ℝ)+1)^3 ≤ (K^m)^8 := by
  have hm : (m:ℝ)+1 ≤ 2^m := by exact_mod_cast (@Nat.lt_two_pow_self m)
  have h : (2:ℝ)^m * 2^m ≤ K^m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hk : 0 ≤ K := by linarith
  have hm' : ((m:ℝ)+1)^3 ≤ ((2:ℝ)^m)^4 :=
    (pow_le_pow_left₀ (by positivity) hm _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide))
  calc
    _ ≤ (K^m * 2^m)^4 * ((2:ℝ)^m)^4 := mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = (K^m * (2^m * 2^m))^4 := by rw [← mul_pow,mul_assoc]
    _ ≤ (K^m * K^m)^4 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (by positivity)) _
    _ = _ := by ring

/-- Group decay and one separated label together absorb both the layer size and T/B. -/
theorem layer_interpolate (m : ℕ) (hK : 4 ≤ K) (hM : 0 < M) (hV : 0 < V)
    (hv : V^2 ≤ n) (hp : 0 ≤ p) (hε : 0 < ε) (hn : M^3 ≤ n*ε^4)
    (hgroup : p*(K^m)^8 ≤ 1) (hsep : p*n ≤ M*((m:ℝ)+1)) :
    p ≤ ε / (V*K^m*2^m) := by
  have hk : 0 < K := by linarith
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < V^2).trans_le hv
  rw [le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hε.le
  apply le_of_mul_le_mul_right _ (pow_pos hn' 3)
  have hex : (K^m*2^m)^4 * (p*n)^3 ≤ M^3*(K^m)^8 := by
    calc
      _ ≤ (K^m*2^m)^4 * (M*((m:ℝ)+1))^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hsep _) (by positivity)
      _ = M^3*((K^m*2^m)^4*((m:ℝ)+1)^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (layer_exponent m hK) (by positivity)
  calc
    _ = V^4 * p * ((K^m*2^m)^4 * (p*n)^3) := by ring
    _ ≤ ((n:ℝ)^2 * p) * (M^3*(K^m)^8) := by
      have hv' := pow_le_pow_left₀ (sq_nonneg _) hv 2
      rw [← pow_mul] at hv'
      exact mul_le_mul (mul_le_mul_of_nonneg_right hv' hp) hex (by positivity) (by positivity)
    _ = (n:ℝ)^2 * M^3 * (p*(K^m)^8) := by ring
    _ ≤ (n:ℝ)^2 * M^3 := mul_le_of_le_one_right (by positivity) hgroup
    _ ≤ (n:ℝ)^2 * (n*ε^4) := mul_le_mul_of_nonneg_left hn (sq_nonneg _)
    _ = _ := by ring

theorem layer_geometric (n : ℕ) : (∑ m ∈ range n, (1:ℝ)/2^m) ≤ 2 := by
  have he : (∑ m ∈ range n, (1:ℝ)/2^m) = 2 - 2/2^n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,ih,pow_succ]
      field_simp
      ring
  rw [he]
  exact sub_le_self _ (by positivity)

#print axioms layer_interpolate
end A403329Cofinite