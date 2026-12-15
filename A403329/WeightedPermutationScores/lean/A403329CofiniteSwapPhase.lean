import A403329CofiniteCentralNear

/-! Turns, circular distance and the exact effect of a transposition. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

def turn (x : ℝ) : ℂ := Complex.exp ((↑(2*π*x) : ℂ) * Complex.I)

@[simp] theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_re (x : ℝ) : (turn x).re = cos (2*π*x) := by
  rw [turn,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im, mul_zero,zero_mul,sub_zero,add_zero]

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn, mul_add, add_mul, Complex.exp_add]

theorem turn_period (x : ℝ) (z : ℤ) : turn (x-z) = turn x := by
  have e : turn (z:ℝ) = 1 := by
    unfold turn
    convert Complex.exp_int_mul_two_pi_mul_I z using 2
    push_cast
    ring
  calc
    _ = turn (x-z) * turn z := by rw [e,mul_one]
    _ = _ := by rw [← turn_add,sub_add_cancel]

def arcDist (x : ℝ) := |x - round x|

theorem arcDist_half (x : ℝ) : arcDist x ≤ 1/2 := abs_sub_round x

theorem arcDist_eq {x : ℝ} (h : |x| ≤ 1/2) : arcDist x = |x| :=
  le_antisymm (by simpa using round_le x 0) (fundamental x h _)

private theorem jordan {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) (1/2)) :
    2*y ≤ sin (π*y) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_of_mem hy)
    (show ContinuousOn (fun t : ℝ => 2*t - sin (π*t)) _ by fun_prop)
  have h := hm hy
  dsimp at h
  obtain ⟨ha,hb⟩ := hx
  have compare (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
      2*t - sin (π*t) ≤ 2*x - sin (π*x) := hm ht
  have hs : 0 ≤ sin (π*x) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right pi_pos.le (by linarith))
  rcases le_total x (1/4) with hc|hc
  · have hd := compare (2*x) ⟨by positivity,by linarith⟩
    rw [show π*(2*x) = 2*(π*x) by ring,sin_two_mul] at hd
    linarith only [h,hd,mul_le_mul_of_nonneg_left (cos_le_one (π*x)) hs]
  have hd := compare (2*x-1/2) ⟨by linarith,by linarith⟩
  have he : sin (π*(2*x-1/2)) + 1 = 2*sin (π*x)*cos (π*x-π/2) := by
    rw [show π*(2*x-1/2) = 2*(π*x)-π/2 by ring,sin_sub,sin_pi_div_two,cos_pi_div_two,
      cos_sub, sin_pi_div_two,cos_pi_div_two,cos_two_mul]
    linarith [sin_sq_add_cos_sq (π*x)]
  linarith only [h,hd,he,mul_le_mul_of_nonneg_left (cos_le_one (π*x-π/2)) hs]

theorem turn_chord {x : ℝ} (h : |x| ≤ 1/2) : 4*|x| ≤ ‖turn x - 1‖ := by
  have hs : 2*|x| ≤ |sin (π*x)| := by
    apply (jordan ⟨abs_nonneg x,h⟩).trans
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; exact le_abs_self _
    rw [abs_of_nonpos hx,mul_neg,sin_neg]
    exact neg_le_abs _
  have he : ‖turn x - 1‖^2 = (2*|sin (π*x)|)^2 := by
    have h₁ := Complex.sq_norm_sub_sq_re (turn x)
    rw [turn_norm] at h₁
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
      mul_pow,sq_abs]
    rw [turn_re,show 2*π*x = 2*(π*x) by ring,Real.cos_two_mul]
    rw [turn_re,show 2*π*x = 2*(π*x) by ring,Real.cos_two_mul] at h₁
    linarith only [h₁,Real.sin_sq_add_cos_sq (π*x)]
  exact (show 4*|x| ≤ 2*|sin (π*x)| by linarith).trans
    ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp he.ge)

def swapPhase (θ : Fin n → ℝ) (i j : Fin n) (p : Shuffle n) : ℂ :=
  turn ((θ i - θ j)*((p j).val - ((p i).val : ℝ)))

def carrier (θ : Fin n → ℝ) (p : Shuffle n) : ℂ :=
  turn (∑ i, θ i * (p i).val)

theorem carrier_swap (θ : Fin n → ℝ) (i j : Fin n) (p : Shuffle n) :
    carrier θ (p * Equiv.swap i j) = carrier θ p * swapPhase θ i j p := by
  by_cases hij : i = j
  · subst j
    simp [swapPhase]
  rw [carrier,carrier,swapPhase,← turn_add]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩),
    ← sum_erase_add _ _ (mem_erase.mpr ⟨Ne.symm hij,mem_univ j⟩)]
  have he : ∀ k ∈ (univ.erase i).erase j,
      θ k * ((p * Equiv.swap i j) k).val = θ k * (p k).val := by
    intro k hk
    simp only [mem_erase] at hk
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.1]
  rw [sum_congr rfl he]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

#print axioms turn_chord
#print axioms carrier_swap
end A403329Cofinite
