import A403329CofiniteCentralRank

/-! Integrate the rank cost directly under the comparison law's product measure. -/
noncomputable section
open MeasureTheory Filter Finset
namespace A403329Cofinite
open Density
variable {n : ℕ}

private theorem eval_ae (i : Fin n) : ∀ᵐ u ∂cube n, |u i| ≤ 1/2 :=
  (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => Density.uniform) (i := i)).eventually uniform_ae

private theorem eval_integrable (i : Fin n) :
    Integrable (fun u => u i) (cube n) :=
  (integrable_const (1/2:ℝ)).mono' (measurable_pi_apply i).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using eval_ae i)

private theorem eval_sq_integrable (i : Fin n) :
    Integrable (fun u => u i ^ 2) (cube n) := by
  refine (integrable_const ((1/2:ℝ)^2)).mono' (show Continuous (fun u : Fin n → ℝ => u i ^ 2) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [eval_ae i] with u hu
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hu _

private theorem integral_eval (i : Fin n) (g : ℝ → ℝ) :
    (∫ u, g (u i) ∂cube n) = ∫ t, g t ∂Density.uniform := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k+1) => ℝ)
      (fun _ => Density.uniform) i
    refine (h.integral_comp' (fun p => g p.1)).trans ?_
    rw [integral_fun_fst]
    simp

private theorem integral_eval_sq (i : Fin n) :
    (∫ u, u i ^ 2 ∂cube n) = 1/12 := by
  rw [integral_eval i (fun t => t^2)]
  simpa using uniform_sq 0 1

private theorem integral_abs {y : ℝ} (hy : |y| ≤ 1/2) :
    (∫ t, |t-y| ∂Density.uniform) = y^2 + 1/4 := by
  have h₁ : -(1/2)-y ≤ 0 := by linarith [(abs_le.mp hy).1]
  have h₂ : 0 ≤ 1/2-y := by linarith [(abs_le.mp hy).2]
  have hc : Continuous (fun x : ℝ => |x|) := continuous_id.abs
  rw [uniform_interval, intervalIntegral.integral_comp_sub_right (fun x => |x|),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _)]
  have e₁ : (∫ t in -(1/2)-y..0, |t|) = ∫ t in -(1/2)-y..0, -(t^1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h₁] at ht
    rw [abs_of_nonpos ht.2, pow_one]
  have e₂ : (∫ t in (0:ℝ)..(1/2-y), |t|) = ∫ t in (0:ℝ)..(1/2-y), t^1 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le h₂] at ht
    rw [abs_of_nonneg ht.1, pow_one]
  rw [e₁,e₂,intervalIntegral.integral_neg,power_integral,power_integral]
  norm_num
  ring

theorem cube_distance (i j : Fin n) :
    (∫ u, |u i-u j| ∂cube n) = if j = i then 0 else 1/3 := by
  by_cases hij : j = i
  · simp [hij]
  rw [if_neg hij]
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hij
    have h := measurePreserving_piFinSuccAbove (α := fun _ : Fin (k+1) => ℝ)
      (fun _ => Density.uniform) i
    let g : ℝ × (Fin k → ℝ) → ℝ := fun p => |p.1 - p.2 r|
    have hi : Integrable (fun t => t) Density.uniform :=
      (integrable_const (1/2:ℝ)).mono' measurable_id.aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using uniform_ae)
    have hg : Integrable g (Density.uniform.prod (cube k)) := by
      simpa only [g,one_mul,mul_one] using ((hi.mul_prod
        (integrable_const (μ := cube k) (1:ℝ))).sub ((integrable_const
        (μ := Density.uniform) (1:ℝ)).mul_prod (eval_integrable r))).abs
    refine (h.integral_comp' g).trans ((integral_prod_symm g hg).trans ?_)
    calc
      _ = ∫ v, v r ^ 2 + 1/4 ∂cube k := integral_congr_ae
        ((eval_ae r).mono fun _ hv => integral_abs hv)
      _ = _ := by
        rw [integral_add (eval_sq_integrable r) (integrable_const _), integral_eval_sq]
        norm_num

private theorem dist_int (i j : Fin n) :
    Integrable (fun u => |u i-u j|) (cube n) :=
  ((eval_integrable i).sub (eval_integrable j)).abs

theorem cost_integrable (n : ℕ) : Integrable rankCost (cube n) :=
  ((integrable_const _).add (integrable_finset_sum _ fun i _ => eval_sq_integrable i)).sub
    ((integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      dist_int i j).div_const _)

theorem integral_rankCost (hn : 0 < n) :
    (∫ u, rankCost u ∂cube n) = (2*(n:ℝ)-1)/(12*n) := by
  have hi (i : Fin n) := integrable_finset_sum univ (fun j _ => dist_int i j)
  have h (i : Fin n) : (∑ j : Fin n, if j = i then (0:ℝ) else 1/3) =
      (n:ℝ)/3-1/3 := by
    have he (j : Fin n) : (if j = i then (0:ℝ) else 1/3) =
        1/3-(if j = i then 1/3 else 0) := by split <;> ring
    simp_rw [he]
    simp [sum_sub_distrib,nsmul_eq_mul]
    ring
  unfold rankCost dispersion
  rw [integral_sub (by exact (integrable_const _).add (integrable_finset_sum univ
    fun i _ => eval_sq_integrable i)) (by exact (integrable_finset_sum univ fun i _ => hi i).div_const _),
    integral_add (integrable_const _) (integrable_finset_sum univ fun i _ => eval_sq_integrable i),
    integral_div (2*(n:ℝ)), integral_finset_sum _ (fun i _ => eval_sq_integrable i),
    integral_finset_sum _ (fun i _ => hi i)]
  simp_rw [integral_eval_sq, integral_finset_sum _ (fun j _ => dist_int _ j),
    cube_distance, h]
  simp [nsmul_eq_mul]
  field_simp
  ring

#print axioms cube_distance
#print axioms integral_rankCost
end A403329Cofinite