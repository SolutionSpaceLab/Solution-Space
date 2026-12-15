import A403329CofiniteSwap
import A403329CofiniteOutlierPhase

/-! Formula (17) for the actual centered characteristic function.
No concentration hypothesis or smallness assumption on W/n is needed. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {w : Weight} {n R : ℕ} {u z η W : ℝ}

private theorem turn_im (x : ℝ) : (turn x).im = sin (2*π*x) := by
  rw [turn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]

/-- The centering factor has norm one. The imaginary part of the full
centered sum vanishes by reflection of the standard labels. -/
theorem phi_carrier_norm (hw : StrictMono w) (hn : 2 ≤ n) (u : ℝ) :
    |phi w n (u*scale w n)| * n.factorial = ‖∑ p, carrier (angles w n u) p‖ := by
  let c := -(u * (((n:ℝ)-1)/2 * total w n))
  have e (p : Shuffle n) : turn c * carrier (angles w n u) p =
      turn (u*scale w n * argument w n (lattice w n p)) := by
    have hL := scale_pos hw hn
    have hsum : ∑ i, angles w n u i * (p i).val = u*(lattice w n p:ℝ) := by
      simp [lattice, angles, b, mul_sum, mul_assoc, mul_comm, mul_left_comm]
    rw [carrier, hsum, ← turn_add, argument]
    congr 1
    unfold c
    field_simp
    ring
  have hs : turn c * ∑ p, carrier (angles w n u) p =
      ↑(∑ p : Shuffle n, cos (2*π*(u*scale w n)*argument w n (lattice w n p))) := by
    rw [mul_sum]
    simp_rw [e]
    apply Complex.ext
    · rw [Complex.re_sum, Complex.ofReal_re]
      simp_rw [turn_re, ← mul_assoc (2*π) (u*scale w n)]
    · rw [Complex.im_sum, Complex.ofReal_im]
      simp_rw [turn_im, ← mul_assoc (2*π) (u*scale w n)]
      exact phi_sin_zero w n (u*scale w n)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [phi, abs_div, abs_of_pos hf, div_mul_cancel₀ _ hf.ne', ← Real.norm_eq_abs,
    ← Complex.norm_real, ← hs, norm_mul, turn_norm, one_mul]

theorem phi_outlier (hw : StrictMono w) (hn : 2 ≤ n) (hW : 0 ≤ W) (ξ : ℝ)
    (i : Fin n) (hi : η ≤ arcDist (angles w n u i - ξ)) :
    (n:ℝ) * |phi w n (u*scale w n)| * (4*η) ≤
      16*W + ((misses (angles w n u) ξ (W/n):ℝ)+2)*2 := by
  have h := carrier_outlier (angles w n u) i ξ hW hi
  rw [← phi_carrier_norm hw hn u] at h
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply le_of_mul_le_mul_left _ hf
  exact le_trans (le_of_eq (by ring)) h

theorem phi_formula17_u (hw : StrictMono w) (hn : 2 ≤ n) (hη : 0 < η)
    (hsep : Separated w n η) (hu : |u| ≤ 1/2) (hb : 1/2 ≤ |u| * B w n)
    (hW : 0 ≤ W) (ξ : ℝ) :
    (n:ℝ) * |phi w n (u*scale w n)| ≤
      32*(1+W)/η * ((misses (angles w n u) ξ (W/n):ℝ)+1) := by
  obtain ⟨j,hj,he⟩ := hsep u hu hb ξ
  let i : Fin n := ⟨j,hj⟩
  have hi : η ≤ arcDist (angles w n u i - ξ) := he (round (angles w n u i - ξ))
  have h := phi_outlier hw hn hW ξ i hi
  let m := (misses (angles w n u) ξ (W/n):ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  change _ ≤ 32*(1+W)*(m+1)
  change _ ≤ 16*W+(m+2)*2 at h
  linarith only [h, hm, hW, mul_nonneg hW hm]

theorem outer_frequency (hw : StrictMono w) (hn : 2 ≤ n) (hz : z ∈ outer w n) :
    0 < z/scale w n ∧ z/scale w n ≤ 1/2 ∧ 1/2 < z/scale w n * B w n := by
  obtain ⟨hl,hr⟩ := hz
  have hL := scale_pos hw hn
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn)
  have hz' : 0 < z := lt_trans (by positivity) hl
  refine ⟨by positivity, (div_le_iff₀ hL).mpr (by linarith only [hr]), ?_⟩
  rw [div_mul_eq_mul_div, lt_div_iff₀ hL]
  rw [div_lt_iff₀ (by positivity)] at hl
  linarith only [hl]

/-- Formula (17), l = 0, in the variable of OuterCover, for every arc center. -/
theorem phi_formula17 (hw : StrictMono w) (hn : 2 ≤ n) (hη : 0 < η)
    (hsep : Separated w n η) (hz : z ∈ outer w n) (hW : 0 ≤ W) (ξ : ℝ) :
    (n:ℝ) * |phi w n z| ≤
      32*(1+W)/η * ((misses (angles w n (z/scale w n)) ξ (W/n):ℝ)+1) := by
  obtain ⟨hu,hu',hb⟩ := outer_frequency hw hn hz
  have e := abs_of_pos hu
  have h := phi_formula17_u hw hn hη hsep (e.le.trans hu')
    (by rw [e]; exact hb.le) hW ξ
  rwa [div_mul_cancel₀ z (scale_pos hw hn).ne'] at h

/-- The same separation constant and length threshold work for every W ≥ 0. -/
theorem primitive_formula17 (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w) :
    ∃ η : ℝ, 0 < η ∧ ∃ N ≥ 2, ∀ n ≥ N, ∀ z ∈ outer w n, ∀ W : ℝ, 0 ≤ W → ∀ ξ : ℝ,
      (n:ℝ) * |phi w n z| ≤
        32*(1+W)/η * ((misses (angles w n (z/scale w n)) ξ (W/n):ℝ)+1) := by
  obtain ⟨η,hη,N,hN,hs⟩ := primitive_separation hw hr hp
  exact ⟨η,hη,N,hN,fun n hn _ hz _ hW => phi_formula17 hw (hN.trans hn) hη (hs n hn) hz hW⟩

#print axioms phi_carrier_norm
#print axioms phi_outlier
#print axioms phi_formula17_u
#print axioms outer_frequency
#print axioms phi_formula17
#print axioms primitive_formula17
end A403329Cofinite
