import A403329CofiniteSwapAverage

/-! A shift on the full label interval survives arbitrary deletions. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

def edgeCost (n : ℕ) (x : ℝ) : ℝ := min (((n:ℝ)*arcDist x)^2) 1

theorem edge_nn (n : ℕ) (x : ℝ) : 0 ≤ edgeCost n x := le_min (sq_nonneg _) zero_le_one

private theorem step_exists (hn : 64 ≤ n) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ∃ d : ℕ, 2*d ≤ n ∧ d*t ≤ 1/2 ∧ min ((n:ℝ)*t) 1 ≤ 4*(d*t) := by
  let S := (range (n+1)).filter fun d => 2*d ≤ n ∧ (d:ℝ)*t ≤ 1/2
  have h1 : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by simpa using ht'⟩
  let d := S.max' ⟨1,h1⟩
  have hd : d ∈ S := max'_mem _ _
  obtain ⟨_,hd₁,hd₂⟩ := mem_filter.mp hd
  refine ⟨d,hd₁,hd₂,?_⟩
  by_cases h : n ≤ 4*d
  · apply (min_le_left _ _).trans
    have h' : (n:ℝ) ≤ 4*d := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h' ht]
  have hle : 1 ≤ d := le_max' _ _ h1
  have he : ¬ (↑(d+1:ℕ):ℝ)*t ≤ 1/2 := by
    intro e
    have hs : d+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,e⟩
    exact (Nat.not_succ_le_self d) (le_max' _ _ hs)
  apply (min_le_right _ _).trans
  push_cast at he
  have h' : (1:ℝ) ≤ d := by exact_mod_cast hle
  linarith only [he,mul_le_mul_of_nonneg_right h' ht]

theorem strong_shift (hn : 64 ≤ n) (x : ℝ) :
    ∃ d : ℕ, 2*d ≤ n ∧ edgeCost n x ≤ ‖turn (x*d) - 1‖^2 := by
  obtain ⟨d,hd,hx,he⟩ := step_exists hn _ (abs_nonneg _) (arcDist_half x)
  refine ⟨d,hd,?_⟩
  have hh : |(x-round x)*d| = d*arcDist x := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),mul_comm,arcDist]
  have hc := turn_chord (hh.trans_le hx)
  rw [hh, sub_mul, show (round x : ℝ)*d = ↑(round x * (d:ℤ)) by push_cast; rfl,
    turn_period] at hc
  have h0 : 0 ≤ (n:ℝ)*arcDist x := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hp := pow_le_pow_left₀ (le_min h0 zero_le_one) (he.trans hc) 2
  unfold edgeCost
  rcases le_total ((n:ℝ)*arcDist x) 1 with h|h
  · rw [min_eq_left h] at hp
    exact (min_le_left _ _).trans hp
  rw [min_eq_right h,one_pow] at hp
  exact (min_le_right _ _).trans hp

private theorem shift_sum (F : ℕ → ℝ) (hF : ∀ y, 0 ≤ F y)
    {d : ℕ} (hd : 2*d ≤ n) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ y, E ≤ 2*(F y + F (d+y))) :
    n*E ≤ 8 * ∑ y ∈ range n, F y := by
  have hs := sum_le_sum (s := range (n-d)) (fun y _ => h y)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib] at hs
  have ha : ∑ y ∈ range (n-d), F y ≤ ∑ y ∈ range n, F y :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => hF i
  have hb := sum_range_add F d (n-d)
  rw [Nat.add_sub_of_le (show d ≤ n by omega)] at hb
  have hc : (n:ℝ) ≤ 2*↑(n-d) := by exact_mod_cast (show n ≤ 2*(n-d) by omega)
  linarith only [mul_le_mul_of_nonneg_right hc hE,ha,hb,hs,
    sum_nonneg (s := range d) (f := F) (fun i _ => hF i)]

/-- The center a can be any real number. A is the actual unused set of labels. -/
theorem pool_loss (hn : 64 ≤ n) (A : Finset ℕ) (ha : A ⊆ range n)
    (hc : 15*n ≤ 16*A.card) (x a : ℝ) :
    A.card * (edgeCost n x / 12) ≤ ∑ y ∈ A, ‖turn (x*(y-a)) - 1‖^2 := by
  let E := edgeCost n x
  let G (y : ℕ) := ‖turn (x*(y-a)) - 1‖^2
  let F (y : ℕ) := if y ∈ A then G y else E/2
  have hE : 0 ≤ E := edge_nn _ _
  have hF (y : ℕ) : 0 ≤ F y := by unfold F G; split <;> positivity
  obtain ⟨d,hd,h⟩ := strong_shift hn x
  have hc' (y : ℕ) : E ≤ 2*(F y + F (d+y)) := by
    by_cases hy : y ∈ A
    · by_cases hz : d+y ∈ A
      · simp only [F, if_pos hy, if_pos hz,G]
        let z := turn (x*(y-a))
        let w := turn (x*((↑(d+y:ℕ):ℝ)-a))
        have e : ‖turn (x*d)-1‖ = ‖w-z‖ := by
          have ew : w = turn (x*d)*z := by
            unfold w z
            rw [← turn_add]; congr 1; push_cast; ring
          rw [ew,← sub_one_mul,norm_mul,show ‖z‖ = 1 from turn_norm _,mul_one]
        rw [e] at h
        have hb := dist_triangle w 1 z
        rw [dist_comm (1:ℂ) z] at hb
        simp only [dist_eq_norm] at hb
        apply h.trans
        apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
        change _ ≤ 2*(‖z-1‖^2 + ‖w-1‖^2)
        linarith only [sq_nonneg (‖w-1‖ - ‖z-1‖)]
      rw [show F (d+y) = E/2 by simp [F,hz]]
      linarith [hF y]
    rw [show F y = E/2 by simp [F,hy]]
    linarith [hF (d+y)]
  have hs := shift_sum F hF hd hE hc'
  have ht : (∑ y ∈ range n, F y) = ∑ y ∈ A, G y + ((n:ℝ)-A.card)*(E/2) := by
    rw [← sum_sdiff ha,add_comm]
    congr 1
    · exact sum_congr rfl fun i hi => if_pos hi
    have he : (∑ y ∈ range n \ A, F y) = ∑ _ ∈ range n \ A, E/2 :=
      sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    rw [he,sum_const,nsmul_eq_mul,card_sdiff ha,Nat.cast_sub (card_le_card ha),card_range]
  rw [ht] at hs
  have hc₁ : 15*(n:ℝ) ≤ 16*A.card := by exact_mod_cast hc
  have hc₂ : (A.card:ℝ) ≤ n := by exact_mod_cast (card_le_card ha).trans_eq (card_range _)
  change A.card * (E/12) ≤ ∑ y ∈ A, G y
  linarith only [hs,mul_le_mul_of_nonneg_right hc₁ hE,mul_le_mul_of_nonneg_right hc₂ hE]

#print axioms strong_shift
#print axioms pool_loss
end A403329Cofinite
