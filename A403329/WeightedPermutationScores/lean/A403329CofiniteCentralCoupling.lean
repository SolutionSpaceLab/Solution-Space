import A403329CofiniteCentralCube

/-! Transfer a closed window from the independent sum to the original permutation law. -/
noncomputable section
open MeasureTheory Filter Finset
namespace A403329Cofinite
open Density
variable {n : ℕ} {w : Weight} {h : ℝ}

def hit (y h : ℝ) : ℝ → ℝ :=
  (Set.Icc (y-h) (y+h)).indicator fun _ => 1

theorem hit_eq (y h t : ℝ) : hit y h t = if |t-y| ≤ h then 1 else 0 := by
  have he : t ∈ Set.Icc (y-h) (y+h) ↔ |t-y| ≤ h := by
    rw [Set.mem_Icc,abs_le]; constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp [hit,Set.indicator,he]

def windowProb (w : Weight) (n : ℕ) (y h : ℝ) :=
  (∑ p : Shuffle n, hit y h (argument w n (lattice w n p))) / n.factorial

def orbit (w : Weight) (n : ℕ) (y h : ℝ) (u : Fin n → ℝ) :=
  (∑ p : Shuffle n, hit y h (linear (coeff w n) n (u ∘ p))) / n.factorial

private theorem hit_bound (hh : 0 < h) (x z y : ℝ) :
    (h/4)^2 * (hit y (3*h/4) x - hit y h z) ≤ (z-x)^2 := by
  rw [hit_eq,hit_eq]
  split_ifs with hx hz hz
  · simpa using sq_nonneg (z-x)
  · have ht : |z-y| ≤ |z-x| + |x-y| := abs_sub_le _ _ _
    rw [sub_zero, mul_one, ← sq_abs (z-x)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · nlinarith only [sq_nonneg (h/4), sq_nonneg (z-x)]
  · simpa using sq_nonneg (z-x)

theorem orbit_transfer (hw : StrictMono w) (hn : 2 ≤ n) (hh : 0 < h)
    (y : ℝ) (u : Fin n → ℝ) :
    ((n:ℝ)-1)*(h/4)^2 * (orbit w n y (3*h/4) u - windowProb w n y h) ≤
      rankCost u := by
  obtain ⟨q,hq⟩ := ordered u
  let e := fun i => grid n i - u (q i)
  let a := fun i : Fin n => coeff w n i
  have ha : ∑ i, a i ^ 2 = 1 :=
    (Fin.sum_univ_eq_sum_range (fun j => coeff w n j ^ 2) n).trans (coeff_sq hw hn)
  have hv := shuffle_sq hn a e (coeff_sum w (by omega)) ha
  have hc : ∑ i, e i ^ 2 = rankCost u := rank_cost (by omega) u q hq
  rw [hc] at hv
  have hp (p : Shuffle n) :
      (h/4)^2 * (hit y (3*h/4) (linear (coeff w n) n (u ∘ ((Equiv.mulLeft q) p))) -
        hit y h (argument w n (lattice w n p))) ≤ (∑ i, a i * e (p i))^2 := by
    rw [← lattice_linear w p]
    have he : ∑ i, a i * e (p i) = linear (coeff w n) n (grid n ∘ p) -
        linear (coeff w n) n (u ∘ ((Equiv.mulLeft q) p)) := by
      simp [linear,a,e,mul_sub,sum_sub_distrib]
    rw [he]
    exact hit_bound hh _ _ _
  have hb := sum_le_sum (s := univ) fun p _ => hp p
  rw [← mul_sum, sum_sub_distrib,
    Equiv.sum_comp (Equiv.mulLeft q) (fun p => hit y (3*h/4)
      (linear (coeff w n) n (u ∘ p)))] at hb
  have hn' : 0 ≤ (n:ℝ)-1 := by
    apply sub_nonneg.mpr
    exact_mod_cast (show 1 ≤ n by omega)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [orbit,windowProb,← sub_div,← mul_div_assoc, div_le_iff₀ hf,mul_assoc,mul_comm (rankCost u)]
  exact (mul_le_mul_of_nonneg_left hb hn').trans hv

private theorem orbit_term_int (w : Weight) (y h : ℝ) (p : Shuffle n) :
    Integrable (fun u => hit y h (linear (coeff w n) n (u ∘ p))) (cube n) := by
  refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun u => ?_)
  · have hf : Continuous (fun u : Fin n → ℝ => u ∘ p) := by
      apply continuous_pi; intro i; exact continuous_apply _
    exact ((measurable_const.indicator measurableSet_Icc).comp
      ((linear_meas _ _).comp hf.measurable)).aestronglyMeasurable
  · rw [hit_eq]
    split <;> norm_num

theorem orbit_law (hw : StrictMono w) (hn : 2 ≤ n) (y h : ℝ) :
    (∫ u, orbit w n y h u ∂cube n) = ∫ t in Set.Icc (y-h) (y+h), comparison w n t := by
  let s := Set.Icc (y-h) (y+h)
  have hs : MeasurableSet s := measurableSet_Icc
  let X := linear (coeff w n) n
  have he (p : Shuffle n) :
      (∫ u, hit y h (X (u ∘ p)) ∂cube n) = (cube n).real (X ⁻¹' s) := by
    have mp := measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ)
      (fun _ => Density.uniform) p.symm
    have eq (u : Fin n → ℝ) :
        MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p.symm u = u ∘ p := by
      ext i
      change Equiv.piCongrLeft (fun _ : Fin n => ℝ) p.symm u i = u (p i)
      simp
    have ht := mp.integral_comp' (fun u => hit y h (X u))
    simp_rw [eq] at ht
    refine ht.trans ?_
    have ind (u : Fin n → ℝ) : hit y h (X u) =
        (X ⁻¹' s).indicator (fun _ => (1:ℝ)) u := by
      by_cases hu : X u ∈ s <;> simp [hit, ← show s = Set.Icc (y-h) (y+h) from rfl,hu]
    simp_rw [ind]
    rw [integral_indicator_const _ (hs.preimage (linear_meas _ _)), smul_eq_mul,mul_one]
  rw [← comparison_law hw hn hs]
  unfold orbit
  rw [integral_div, integral_finset_sum _ (fun p _ => orbit_term_int w y h p)]
  simp_rw [show linear (coeff w n) n = X from rfl, he]
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp [Shuffle, Fintype.card_perm,nsmul_eq_mul,hf.ne']

theorem interval_transfer (hw : StrictMono w) (hn : 2 ≤ n) (hh : 0 < h) (y : ℝ) :
    ((n:ℝ)-1)*(h/4)^2 *
      ((∫ t in Set.Icc (y-3*h/4) (y+3*h/4), comparison w n t) - windowProb w n y h) ≤
      (2*(n:ℝ)-1)/(12*n) := by
  have hi : Integrable (orbit w n y (3*h/4)) (cube n) :=
    (integrable_finset_sum _ fun p _ => orbit_term_int w y (3*h/4) p).div_const _
  have hle := integral_mono
    ((hi.sub (integrable_const (windowProb w n y h))).const_mul (((n:ℝ)-1)*(h/4)^2))
    (cost_integrable n) (orbit_transfer hw hn hh y)
  rw [integral_rankCost (by omega : 0 < n), integral_const_mul] at hle
  simp only [Pi.sub_apply] at hle
  rw [integral_sub hi (integrable_const _), orbit_law hw hn] at hle
  simpa using hle

#print axioms orbit_transfer
#print axioms orbit_law
#print axioms interval_transfer
end A403329Cofinite