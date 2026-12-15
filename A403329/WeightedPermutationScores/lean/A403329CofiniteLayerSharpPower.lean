import A403329CofiniteLayer

/-! At positive levels the extra cost of a long span is at most
32 R^3 R^(17m) ≤ R^(25m). The endpoint-pair estimate costs even less. -/
noncomputable section
namespace A403329Cofinite
namespace SharpLayer

variable {m R : ℕ} {K a b δ : ℝ}

private theorem absorb (hR : 2 ≤ R) (hK : (R:ℝ)^25 ≤ K) {k : ℕ}
    (hk : k ≤ 25*m) : (R:ℝ)^k ≤ K^m := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  apply (pow_le_pow_right₀ hr hk).trans
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hK _

theorem short_cost (hR : 2 ≤ R) (hK : (R:ℝ)^25 ≤ K) (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 ≤ δ) (hs : b ≤ 2*a*(R:ℝ)^(4*m)) :
    ((m:ℝ)+1)^2*(64*δ) ≤ 64*a*δ*K^m/b := by
  have hcount : (m:ℝ)+1 ≤ (R:ℝ)^m := by
    have h : m+1 ≤ 2^m := Nat.lt_two_pow_self
    exact_mod_cast h.trans (Nat.pow_le_pow_left hR m)
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  rw [le_div_iff₀ hb]
  calc
    _ ≤ ((R:ℝ)^m)^2*(64*δ)*((R:ℝ)*a*(R:ℝ)^(4*m)) := by
      have ht := hs.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr ha) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hcount 2) (by positivity)) ht hb.le (by positivity)
    _ = 64*a*δ*(R:ℝ)^(m*2+1+4*m) := by
      rw [pow_add,pow_succ,pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb hR hK (by omega)) (by positivity)

theorem long_cost (hR : 2 ≤ R) (hK : (R:ℝ)^25 ≤ K) (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 < b) (hδ : 0 ≤ δ) :
    2048*a*(R:ℝ)^3*(R:ℝ)^(17*m)*δ/b ≤ 64*a*δ*K^m/b := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hc : (32:ℝ) ≤ (R:ℝ)^5 := by
    exact (show (32:ℝ) ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hr 5)
  apply div_le_div_of_nonneg_right _ hb.le
  calc
    _ = 64*a*δ*(32*((R:ℝ)^3*(R:ℝ)^(17*m))) := by ring
    _ ≤ 64*a*δ*((R:ℝ)^5*((R:ℝ)^3*(R:ℝ)^(17*m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = 64*a*δ*(R:ℝ)^(5+(3+17*m)) := by rw [pow_add,pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb hR hK (by omega)) (by positivity)

end SharpLayer
#print axioms SharpLayer.short_cost
#print axioms SharpLayer.long_cost
end A403329Cofinite
