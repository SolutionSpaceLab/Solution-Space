import A403329CofiniteDispersedFactorial

/-! From sparse rows to the actual centred characteristic function. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {n J k : ℕ} {u W γ τ : ℝ} {s : Finset (Fin n)}

/-- The real-part bound suffices even for unordered weights. For zero scale
all the normalised weights on the prefix vanish. -/
theorem phi_carrier_le (w : Weight) (hn : 2 ≤ n) (u : ℝ) :
    |phi w n (u*scale w n)| * n.factorial ≤ ‖∑ p, carrier (angles w n u) p‖ := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  by_cases hL : scale w n = 0
  · have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have ht : T w n = 0 := (mul_eq_zero.mp hL).resolve_left hn'.ne'
    have hb (i : ℕ) (hi : i < n) : b w i = avg w n := by
      have h := T_deviation w hi
      rw [ht, abs_nonpos_iff, sub_eq_zero] at h
      exact h
    have ha : avg w n = 0 := (hb 0 (by omega)).symm.trans (b_zero w)
    have he (i : Fin n) : angles w n u i = 0 := by rw [angles, hb _ i.isLt, ha, mul_zero]
    apply (mul_le_mul_of_nonneg_right (phi_bound w n _) hf.le).trans
    simp [carrier, he, Shuffle, Fintype.card_perm, nsmul_eq_mul]
  let c := -(u * (((n:ℝ)-1)/2 * total w n))
  have e (p : Shuffle n) : (turn c * carrier (angles w n u) p).re =
      Real.cos (2*Real.pi*(u*scale w n)*argument w n (lattice w n p)) := by
    have hsum : ∑ i, angles w n u i * (p i).val = u*(lattice w n p:ℝ) := by
      simp [lattice, angles, b, mul_sum, mul_assoc, mul_comm, mul_left_comm]
    rw [carrier, hsum, ← turn_add, turn_re, argument]
    congr 1
    unfold c
    field_simp
    ring
  rw [phi, abs_div, abs_of_pos hf, div_mul_cancel₀ _ hf.ne']
  simp_rw [← e, ← Complex.re_sum, ← mul_sum]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, turn_norm, one_mul]

theorem phi_sparse_sq (hn : 2 ≤ n) (hγ : 0 < γ)
    (hτ : 0 < τ) (hW : 1/τ ≤ W) (hsize : γ*n ≤ (s.card:ℝ))
    (hs : ∀ c : ℝ, ((s ∩ arcSet (angles w n u) c (W/n)).card : ℝ) ≤ τ*n) :
    |phi w n (u*scale w n)|^2 ≤ 3^n * (6*τ/γ)^s.card := by
  have hk := card_le_card (subset_univ s)
  rw [card_univ, Fintype.card_fin] at hk
  apply cancel_sym_factorials hγ hτ hk hsize
  apply (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (phi_carrier_le w hn u) (Nat.cast_nonneg _)) 2).trans
  exact (symPhase_cauchy _ _).trans (mul_le_mul_of_nonneg_left
    (symPhase_energy (by omega) hτ hW hs) (Nat.cast_nonneg _))

/-- Arbitrary positive thresholds. The actual residual cardinality is retained. -/
theorem phi_not_covers_sq (hn : 2 ≤ n) (hγ : 0 < γ)
    (hτ : 0 < τ) (hJ : 1 ≤ (J:ℝ)*τ) (hW : 1/τ ≤ W)
    (hc : ¬ Covers (angles w n u) J W γ) :
    ∃ k : ℕ, γ*n < (k:ℝ) ∧ k ≤ n ∧
      |phi w n (u*scale w n)|^2 ≤ 3^n * (6*τ/γ)^k := by
  obtain ⟨s, hk, hs⟩ := sparse_of_not_covers hτ hJ hc
  have h := card_le_card (subset_univ s)
  rw [card_univ, Fintype.card_fin] at h
  exact ⟨s.card, hk, h, phi_sparse_sq hn hγ hτ hW hk.le hs⟩

theorem dispersed_decay {A p : ℝ} (hA : 2 ≤ A) (hp : 0 ≤ p)
    (hγ : 0 < γ) (hτ : 0 < τ) (hk : γ*n ≤ (k:ℝ))
    (hb : 6*τ/γ ≤ A ^ (-(4/γ))) (h : p^2 ≤ 3^n * (6*τ/γ)^k) :
    p * A^n ≤ 1 := by
  have ha : 0 < A := by linarith
  have hx : -(4/γ)*(k:ℝ) ≤ -((n:ℝ)*(↑(4:ℕ):ℝ)) := by
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hγ]
    push_cast
    linarith only [hk]
  have hsmall : (6*τ/γ)^k ≤ ((A^n)^4)⁻¹ := by
    calc
      _ ≤ (A ^ (-(4/γ)))^k := pow_le_pow_left₀ (by positivity) hb k
      _ = A ^ (-(4/γ)*(k:ℝ)) := (Real.rpow_mul_natCast ha.le _ k).symm
      _ ≤ A ^ (-((n:ℝ)*(↑(4:ℕ):ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hx
      _ = _ := by rw [Real.rpow_neg ha.le, Real.rpow_natCast_mul ha.le, Real.rpow_natCast]
  have hbig : (3:ℝ)^n ≤ (A^n)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) n
  apply (sq_le_sq₀ (by positivity) zero_le_one).mp
  rw [mul_pow, one_pow]
  apply (mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul hbig hsmall (by positivity) (sq_nonneg _))) (sq_nonneg _)).trans
  have hpos : 0 < A^n := by positivity
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, ← pow_add, div_self (by positivity)]

#print axioms phi_carrier_le
#print axioms phi_sparse_sq
#print axioms phi_not_covers_sq
#print axioms dispersed_decay
end A403329Cofinite
