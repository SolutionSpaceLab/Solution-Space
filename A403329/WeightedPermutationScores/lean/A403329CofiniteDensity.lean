import A403329CofiniteDensityLaw

/-! Hudi He / Solution Space, A403329 follow-up B, §2, Lemma 2 and the reduction for A. -/
noncomputable section
open MeasureTheory Finset
namespace A403329Cofinite
open Density

def coeff (w : Weight) (n i : ℕ) : ℝ := (b w i - avg w n) / T w n

/-- The version used in both (6) and (7). Only n ≥ 2 enters either proof. -/
def comparison (w : Weight) (n : ℕ) : ℝ → ℝ := series (coeff w n) (n-1)

variable {w : Weight} {n R : ℕ}

theorem coeff_ends (hw : StrictMono w) (hn : 2 ≤ n) :
    coeff w n 0 < 0 ∧ 0 < coeff w n (n-1) := by
  have hb := b_strict hw (show 0 < n-1 by omega)
  have hp : (0:ℝ) < n := by positivity
  have hav : b w 0 < avg w n := by
    rw [avg, lt_div_iff₀ hp, total, mul_comm]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_lt_sum (s := range n) (f := fun _ => b w 0) (g := b w)
        (fun i _ => (b_strict hw).monotone (Nat.zero_le i))
        ⟨n-1,mem_range.mpr (by omega),hb⟩)
  have hlast : avg w n < b w (n-1) := by
    rw [avg, div_lt_iff₀ hp, total, mul_comm]
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      (sum_lt_sum (s := range n) (f := b w) (g := fun _ => b w (n-1))
        (fun i hi => (b_strict hw).monotone (by have := mem_range.mp hi; omega))
        ⟨0,mem_range.mpr (by omega),hb⟩)
  exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr hav) (T_pos hw hn),
    div_pos (sub_pos.mpr hlast) (T_pos hw hn)⟩

theorem coeff_sq (hw : StrictMono w) (hn : 2 ≤ n) :
    ∑ i ∈ range n, coeff w n i ^ 2 = 1 := by
  simp only [coeff, div_pow, ← sum_div, ← T_sq]
  exact div_self (pow_ne_zero _ (T_pos hw hn).ne')

theorem comparison_shape (w : Weight) (n : ℕ) : Shape (comparison w n) :=
  series_shape _ _

theorem comparison_continuous (hw : StrictMono w) (hn : 2 ≤ n) :
    Continuous (comparison w n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hn ⊢
  exact series_continuous (k := k) (coeff_ends hw hn).2.ne'

theorem comparison_law (hw : StrictMono w) (hn : 2 ≤ n)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (cube n).real (linear (coeff w n) n ⁻¹' s) = ∫ t in s, comparison w n t := by
  have h := series_law (coeff_ends hw hn).1.ne (n-1) hs
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact h

theorem comparison_moments (hw : StrictMono w) (hn : 2 ≤ n) :
    Moments (comparison w n) 1 (∑ i ∈ range n, coeff w n i ^ 4) := by
  have h := series_moments (coeff_ends hw hn).1.ne (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), coeff_sq hw hn] at h
  exact h

/-- The stronger constant holds for every n ≥ 2, at every point of the closed interval. -/
theorem comparison_strong (hw : StrictMono w) (hn : 2 ≤ n)
    {r x : ℝ} (hr : 0 < r) (hr' : r < 1/2) (hx : |x| ≤ r) :
    3 * (1-4*r^2)^2 * Real.sqrt (1-4*r^2) / 32 ≤ comparison w n x := by
  have hs := comparison_shape w n
  have hm := comparison_moments hw hn
  refine moment_bound hs.nn hs.mono hs.int (hs.int_pow 2) (hs.int_pow 4)
    hm.mass hm.second ?_ hr hr' hx
  rw [hm.fourth, one_pow]
  exact sub_le_self _ (div_nonneg (sum_nonneg fun i _ => by positivity) (by norm_num))

theorem comparison_lower (hw : StrictMono w) (hn : 2 ≤ n)
    {r x : ℝ} (hr : 0 < r) (hr' : r < 1/2) (hx : |x| ≤ r) :
    lower r ≤ comparison w n x := by
  apply le_trans _ (comparison_strong hw hn hr hr' hx)
  unfold lower
  linarith only [mul_nonneg (sq_nonneg (1-4*r^2)) (Real.sqrt_nonneg (1-4*r^2))]

theorem lemma2 (hw : StrictMono w) : DensityLower (comparison w) :=
  fun _ hr hr' => ⟨2, fun _ hn _ hx => comparison_lower hw hn hr hr' hx⟩

/-- Finite-error version: the starting length N is the same as for the error bound in (6). -/
theorem comparison_estimate (hw : StrictMono w) {N : ℕ} (hN : 2 ≤ N)
    (h6 : ∀ n ≥ N, ∀ m, |scale w n * probZ w n m -
      comparison w n (argument w n m)| < lower (radius R)/2) : CountBound w R N :=
  estimate (f := comparison w) hw hN h6 fun _ hn _ hx =>
    comparison_lower hw (hN.trans hn) (radius_ok R).1 (radius_ok R).2 hx

/-- The explicit threshold from §2, with only the finite-error clause of (6). -/
theorem comparison_cover (hw : StrictMono w) (hr : Ratio w R)
    {N : ℕ} (hN : 2 ≤ N)
    (h6 : ∀ n ≥ N, ∀ m, |scale w n * probZ w n m -
      comparison w n (argument w n m)| < lower (radius R)/2)
    {d : ℕ} (hd : threshold w R N ≤ d) : Present w d :=
  cover_from hw hr hN (comparison_estimate hw hN h6) hd

/-- Require (6) only in the primitive case, equivalently in the presence of (5). -/
theorem theoremA_of_local (hw : StrictMono w) (hr : Ratio w R)
    (h6 : Primitive w → LocalLimit w (comparison w)) : Cofinite w ↔ Primitive w :=
  theoremA hw hr fun _ _ j hj c hc =>
    ⟨comparison w, h6 ((primitive_iff hw).mpr ⟨j,hj,c,hc⟩), lemma2 hw⟩

theorem theoremA_growth_of_local (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (h6 : LocalLimit w (comparison w)) : Superpoly w :=
  theoremA_growth hw hr hp fun _ _ _ _ _ _ => ⟨comparison w,h6,lemma2 hw⟩

#print axioms Density.moment_bound
#print axioms coeff_ends
#print axioms coeff_sq
#print axioms comparison_shape
#print axioms comparison_continuous
#print axioms comparison_law
#print axioms comparison_moments
#print axioms comparison_strong
#print axioms comparison_lower
#print axioms lemma2
#print axioms comparison_estimate
#print axioms comparison_cover
#print axioms theoremA_of_local
#print axioms theoremA_growth_of_local

end A403329Cofinite
