import A403329CofiniteLayerSample

/-! The length of the sparse list absorbs the n-dependent alphabet.
All counts before the width estimate are natural numbers. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n m p R D : ℕ} {W : ℝ}

theorem sample_stride (hR : 2 ≤ R) (hn : R^2 ≤ n) (m : ℕ) :
    ∃ p : ℕ, 0 < p ∧ p ≤ m+1 ∧ (R^p)^2 ≤ n ∧ n^(m/p) ≤ R^(4*m) := by
  let s := (range (m+2)).filter fun i => (R^i)^2 ≤ n
  have h : 1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega), by simpa⟩
  let p := s.max' ⟨1,h⟩
  have hp : 1 ≤ p := le_max' _ _ h
  obtain ⟨hl,hq⟩ := mem_filter.mp (show p ∈ s from max'_mem _ _)
  rw [mem_range] at hl
  refine ⟨p,hp,by omega,hq,?_⟩
  by_cases hm : m < p
  · rw [Nat.div_eq_of_lt hm, pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  have ht : n < (R^(p+1))^2 := by
    by_contra! he
    have hh : p+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
    exact not_le_of_gt (Nat.lt_succ_self p) (le_max' _ _ hh)
  have hr : 0 < R := by omega
  have hb : n ≤ R^(4*p) := by
    rw [← pow_mul] at ht
    exact ht.le.trans (Nat.pow_le_pow_right hr (by omega))
  apply (Nat.pow_le_pow_left hb (m/p)).trans
  rw [← pow_mul, Nat.mul_assoc]
  exact Nat.pow_le_pow_right hr (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

theorem sample_resolution (hR : 2 ≤ R) (hW : 1 ≤ W) (hn : (16*W)^2 ≤ (n:ℝ))
    (hp : (R^p)^2 ≤ n) :
    8*R^p ≤ n ∧ 2*(W/n) + 1/(↑(8*R^p : ℕ):ℝ) ≤ 1/(4*(R:ℝ)^p) := by
  have hr : 0 < (R:ℝ) := by positivity
  have hw : 0 < W := by linarith
  have hn' : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hn
  have hq : ((R:ℝ)^p)^2 ≤ n := by exact_mod_cast hp
  have hb : 16*W*(R:ℝ)^p ≤ n := by
    nlinarith only [hn,hq,sq_nonneg (16*W-(R:ℝ)^p)]
  constructor
  · have hh := mul_le_mul_of_nonneg_right (show (8:ℝ) ≤ 16*W by linarith)
      (show 0 ≤ (R:ℝ)^p by positivity)
    exact_mod_cast hh.trans hb
  · push_cast
    have he : 2*(W/n) ≤ 1/(8*(R:ℝ)^p) := by
      rw [← mul_div_assoc, div_le_div_iff₀ hn' (by positivity)]
      linarith only [hb]
    calc
      _ ≤ 1/(8*(R:ℝ)^p) + 1/(8*(R:ℝ)^p) := add_le_add he le_rfl
      _ = _ := by field_simp; ring

abbrev LayerCode (n m p D C : ℕ) :=
  Fin (2*D*C) × Fin p × Fin D × (Fin (m/p) → Option (Fin n × Fin D))

theorem layerCode_card (C : ℕ) (hR : 2 ≤ R) (hn : 2 ≤ n) (hp : p ≤ m+1)
    (hd : 8*R^p ≤ n) (hb : n^(m/p) ≤ R^(4*m)) :
    Fintype.card (LayerCode n m p (8*R^p) C) ≤ 128*C*R^3*(R^15)^m := by
  have hr : 0 < R := by omega
  have hq : p ≤ R^p :=
    (Nat.lt_two_pow_self (n := p)).le.trans (Nat.pow_le_pow_left hR _)
  have ht : n*(8*R^p)+1 ≤ n^3 := by
    calc
      _ ≤ n^2+n^2 := Nat.add_le_add (by simpa [sq] using Nat.mul_le_mul_left n hd)
        (Nat.one_le_pow _ _ (by omega))
      _ = n^2*2 := by ring
      _ ≤ n^2*n := Nat.mul_le_mul_left _ hn
      _ = n^3 := by ring
  have hs : (n*(8*R^p)+1)^(m/p) ≤ R^(12*m) := by
    apply (Nat.pow_le_pow_left ht (m/p)).trans
    rw [← pow_mul, Nat.mul_comm 3, pow_mul]
    exact (Nat.pow_le_pow_left hb 3).trans_eq (by rw [← pow_mul]; congr 1; omega)
  simp only [LayerCode, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_option]
  calc
    _ ≤ 2*(8*R^p)*C*(R^p*(8*R^p*R^(12*m))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hq (Nat.mul_le_mul_left _ hs))
    _ = 128*C*R^(3*p+12*m) := by rw [pow_add, Nat.mul_comm 3 p, pow_mul]; ring
    _ ≤ 128*C*R^(3+15*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
    _ = _ := by rw [pow_add, pow_mul]; ring

#print axioms sample_stride
#print axioms sample_resolution
#print axioms layerCode_card
end A403329Cofinite
