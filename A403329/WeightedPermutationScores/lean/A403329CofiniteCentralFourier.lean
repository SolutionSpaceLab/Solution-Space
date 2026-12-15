import A403329CofiniteCentralOrthogonal

/-! Half-period lattice inversion. Reversing the labels cancels the imaginary part. -/
noncomputable section
open MeasureTheory Finset Real
namespace A403329Cofinite
variable {w : Weight} {n : ℕ}

/-- The real part of the centered characteristic function at frequency z/(nT). -/
def phi (w : Weight) (n : ℕ) (z : ℝ) :=
  (∑ p : Shuffle n, cos (2*π*z*argument w n (lattice w n p))) / n.factorial

theorem phi_continuous (w : Weight) (n : ℕ) : Continuous (phi w n) := by
  unfold phi
  fun_prop

theorem phi_bound (w : Weight) (n : ℕ) (z : ℝ) : |phi w n z| ≤ 1 := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [phi, abs_div, abs_of_pos hf, div_le_iff₀ hf,one_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [Shuffle,Fintype.card_perm] using sum_le_sum (s := (univ : Finset (Shuffle n)))
    (fun p _ => abs_cos_le_one (2*π*z*argument w n (lattice w n p)))

private theorem rev_argument (w : Weight) (p : Shuffle n) :
    argument w n (lattice w n (Fin.revPerm * p)) = -argument w n (lattice w n p) := by
  have hg (i : Fin n) : grid n (Fin.revPerm i) = -grid n i := by
    have he : (Fin.revPerm i).val + (i.val+1) = n := by
      change n-(i.val+1)+(i.val+1) = n
      omega
    have hr : ((Fin.revPerm i).val:ℝ) + (i.val+1) = n := by exact_mod_cast he
    rw [grid, grid, ← neg_div]
    congr 1
    linarith only [hr]
  rw [← lattice_linear,← lattice_linear]
  simp only [Density.linear, Function.comp_apply, Equiv.Perm.mul_apply, hg, mul_neg, sum_neg_distrib]

theorem phi_sin_zero (w : Weight) (n : ℕ) (z : ℝ) :
    (∑ p : Shuffle n, sin (2*π*z*argument w n (lattice w n p))) = 0 := by
  have he := Equiv.sum_comp (Equiv.mulLeft (Fin.revPerm : Shuffle n))
    (fun p => sin (2*π*z*argument w n (lattice w n p)))
  simp only [Equiv.coe_mulLeft, rev_argument, mul_neg, sin_neg, sum_neg_distrib] at he
  linarith only [he]

def wave (w : Weight) (n : ℕ) (m : ℤ) (z : ℝ) :=
  phi w n z * cos (2*π*z*argument w n m)

theorem wave_continuous (w : Weight) (n : ℕ) (m : ℤ) : Continuous (wave w n m) :=
  (phi_continuous w n).mul (by fun_prop)

theorem wave_expand (w : Weight) (n : ℕ) (m : ℤ) (z : ℝ) :
    wave w n m z = (∑ p : Shuffle n,
      cos ((2*π*((lattice w n p:ℝ)-m)/scale w n)*z)) / n.factorial := by
  have he (a : ℤ) : (2*π*((a:ℝ)-m)/scale w n)*z =
      2*π*z*argument w n a - 2*π*z*argument w n m := by unfold argument; ring
  simp_rw [he, cos_sub, sum_add_distrib, ← sum_mul, phi_sin_zero, zero_mul,
    add_zero, wave, phi, div_mul_eq_mul_div]

theorem lattice_inversion (hw : StrictMono w) (hn : 2 ≤ n) (m : ℤ) :
    scale w n * probZ w n m = 2 * ∫ z in (0:ℝ)..(scale w n/2), wave w n m z := by
  have hi (p : Shuffle n) : IntervalIntegrable
      (fun z => cos ((2*π*((lattice w n p:ℝ)-m)/scale w n)*z)) volume 0 (scale w n/2) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [wave_expand]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum (fun p _ => hi p)]
  simp_rw [lattice_orthogonal (scale_pos hw hn), ← mul_sum, probZ_shuffle]
  ring

#print axioms phi_sin_zero
#print axioms lattice_inversion
end A403329Cofinite