import A403329CofiniteSwapArc

/-! The dichotomy holds at every frequency. Only the last application uses the no-wrap band. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

variable {θ : Fin n → ℝ} {W u : ℝ} {h R : ℕ} {w : Weight}

private theorem far_edges (hn : 0 < n) (hW : 2 ≤ W) (i : Fin n) :
    (misses θ (θ i) (W/n/2):ℝ) ≤ ∑ j, edgeCost n (θ j-θ i) := by
  let O := univ \ arcSet θ (θ i) (W/n/2)
  have he (j : Fin n) (hj : j ∈ O) : 1 ≤ edgeCost n (θ j-θ i) := by
    have h := lt_of_not_ge (mt arc_mem.mpr (mem_sdiff.mp hj).2)
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ (by positivity)] at h
    apply le_min _ le_rfl
    exact one_le_pow₀ (by linarith only [h,hW] : 1 ≤ (n:ℝ)*arcDist (θ j-θ i))
  calc
    _ = ∑ _ ∈ O, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one,misses_card]
    _ ≤ ∑ j ∈ O, edgeCost n (θ j-θ i) := sum_le_sum he
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => edge_nn _ _

theorem dispersed_sum (hn : 0 < n) (hW : 2 ≤ W) (hh : 0 < h)
    (hd : ¬ ∃ ξ, Crowded θ h W ξ) :
    (n:ℝ)*(n/(64*(h:ℝ)^2)) ≤ arcSum θ univ := by
  have he (i : Fin n) : (n:ℝ)/(64*(h:ℝ)^2) ≤ ∑ j, edgeCost n (θ j-θ i) := by
    apply le_trans _ (far_edges hn hW i)
    have ha : n ≤ 64*h^2*misses θ (θ i) (W/n/2) :=
      le_of_not_ge fun e => hd ⟨θ i,e⟩
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast ha
  have e := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_comm] at e
  exact e

def decay (h : ℕ) : ℝ := (1/4096)/(2*(64*(h:ℝ)^2))

theorem phi_dispersed (hw : StrictMono w) (hn : 64 ≤ n) (hh : 0 < h) (hW : 2 ≤ W)
    (hd : ¬ ∃ ξ, Crowded (angles w n u) h W ξ) :
    |phi w n (u*scale w n)| ≤ exp (-(decay h*n)) := by
  apply (phi_pair_circle hw hn u).trans
  apply exp_le_exp.mpr
  have ha := dispersed_sum (by omega) hW hh hd
  have hp : (0:ℝ) < n := by positivity
  rw [neg_mul]
  apply neg_le_neg
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 1/4096))
  unfold decay
  exact le_of_eq (by ring)

theorem nearEstimates_proved (hw : StrictMono w) (R : ℕ) : NearEstimates w R := by
  let K := (R:ℝ)+1
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨h,hk'⟩ := exists_nat_gt (2*K^16)
  have hh : 0 < h := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2*K^16) hk')
  let W : ℝ := 64*h
  have ha : 0 < decay h := by unfold decay; positivity
  have hW : 2 ≤ W := by
    unfold W
    exact_mod_cast (show 2 ≤ 64*h by omega)
  refine ⟨1/4096,decay h,W,by norm_num,ha,by linarith,64,fun n hn u hu hb =>
    ⟨phi_pair_near hw hn hu hb,?_⟩⟩
  by_cases hd : ∃ ξ, Crowded (angles w n u) h W ξ
  · obtain ⟨ξ,hc⟩ := hd
    right
    let m := misses (angles w n u) ξ (W/n)
    refine ⟨m,crowded_cluster hn hh (by linarith) hc,?_⟩
    have hr : (R:ℝ) ≤ K := le_add_of_nonneg_right zero_le_one
    apply le_trans _ (phi_concentrated hw (by omega) hh hk hk'.le le_rfl hc)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr m) 8) (abs_nonneg _)
  exact Or.inl (phi_dispersed hw hn hh hW hd)

#print axioms dispersed_sum
#print axioms phi_dispersed
#print axioms nearEstimates_proved
end A403329Cofinite
