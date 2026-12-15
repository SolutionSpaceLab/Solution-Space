import A403329CofiniteCentralPair
import A403329CofiniteCentralCluster

/-! Derivation of an integrable envelope on the entire inner band, including
the nonconcentrated frequencies there. -/
noncomputable section
open Real
namespace A403329Cofinite
variable {w : Weight} {n R : ℕ} {u a c W : ℝ}

/-- Two finite permutation bounds, required only for u B ≤ 1/2. -/
def NearEstimates (w : Weight) (R : ℕ) : Prop :=
  ∃ c a W : ℝ, 0 < c ∧ 0 < a ∧ 0 < W ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ u : ℝ, 0 ≤ u → u*B w n ≤ 1/2 →
    |phi w n (u*scale w n)| ≤ exp (-c * (pairSum w n u/(2*n))) ∧
    (|phi w n (u*scale w n)| ≤ exp (-(a*n)) ∨
      ∃ m : ℕ, Cluster w n m W u ∧ |phi w n (u*scale w n)| * ((R:ℝ)^m)^8 ≤ 1)

private theorem dispersed (hw : StrictMono w) (hn : 2 ≤ n) (hu : 0 ≤ u)
    (hb : u*B w n ≤ 1/2) (ha : 0 < a)
    (he : |phi w n (u*scale w n)| ≤ exp (-(a*n))) :
    |phi w n (u*scale w n)| * (u*scale w n)^2 ≤ (4/a)^4 := by
  have hz : u*scale w n ≤ (n:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left (scale_bound hw hn) hu).trans
    have hb' : u*b w (n-1) ≤ 1 := hb.trans (by norm_num)
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (sq_nonneg _) hb'
  have he' : a*n/4 ≤ exp (a*n/4) := by linarith only [add_one_le_exp (a*n/4)]
  have hp := pow_le_pow_left₀ (by positivity) he' 4
  rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(a*n/4) = a*n by push_cast; ring] at hp
  have hL := scale_pos hw hn
  apply (mul_le_mul he (pow_le_pow_left₀ (by positivity) hz 2) (sq_nonneg _) (exp_pos _).le).trans
  rw [exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hp (show 0 ≤ (4/a)^4 by positivity))
  rw [← mul_pow, show 4/a*(a*n/4) = (n:ℝ) by field_simp; ring, ← pow_mul]

private theorem combine_bounds {p x v C D r : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x)
    (hD : 0 ≤ D)
    (h₁ : p*v^4 ≤ D^2) (h₂ : p*r^8 ≤ 1) (h₃ : x ≤ C*r^2) :
    p*(x*v)^2 ≤ D*C^2 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = (p*v^4)*(p*x^4) := by ring
    _ ≤ D^2 * (p*(C*r^2)^4) :=
      mul_le_mul h₁ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h₃ 4) hp)
        (by positivity) (sq_nonneg _)
    _ = (D*C^2)^2 * (p*r^8) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) h₂

private theorem clustered (hw : StrictMono w) (hr : Ratio w R)
    (hn : 2 ≤ n) (hu : 0 ≤ u) (hu' : u*B w n ≤ 1/2) (hx : 1 ≤ n*u*B w n)
    (hc : 0 < c)
    (he : |phi w n (u*scale w n)| ≤ exp (-c * (pairSum w n u/(2*n))))
    {m : ℕ} (hg : Cluster w n m W u)
    (hm : |phi w n (u*scale w n)| * ((R:ℝ)^m)^8 ≤ 1) :
    |phi w n (u*scale w n)| * (u*scale w n)^2 ≤ (2/c)*(2*W*(b w 1+1))^2 := by
  have hB : 0 < B w n := lt_of_lt_of_le zero_lt_one (B_unit hw hn)
  have hb := pair_exp_lower hw hn (show 0 ≤ 1/B w n by positivity)
    ((div_le_iff₀ hB).mpr hx) (by rw [one_div,inv_mul_cancel₀ hB.ne']) hc he
  have h := combine_bounds (abs_nonneg _) (by positivity)
    (by positivity) hb hm (cluster_width hw hr hn hu hu' hg)
  rwa [show n*u*B w n*(1/B w n*T w n) = u*scale w n by unfold scale; field_simp; ring] at h

theorem near_envelope (hw : StrictMono w) (hr : Ratio w R) (h : NearEstimates w R) :
    ∃ D : ℝ, 0 < D ∧ ∃ N ≥ 2, ∀ n ≥ N, ∀ z : ℝ,
      1 ≤ z → z ≤ scale w n/(2*B w n) → |phi w n z| ≤ D/z^2 := by
  obtain ⟨c,a,W,hc,ha,_,N,he⟩ := h
  let D := (2/c)^2 + (4/a)^4 + (2/c)*(2*W*(b w 1+1))^2
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,hd,N+2,by omega,fun n hn z hz hz' => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hB : 0 < B w n := zero_lt_one.trans_le (B_unit hw hn₂)
  have hL := scale_pos hw hn₂
  have hz₀ : 0 < z := by linarith
  let t := z/scale w n
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t*B w n ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hz'
    rw [show t = z/scale w n from rfl,div_mul_eq_mul_div,div_le_iff₀ hL]
    linarith
  have et : t*scale w n = z := div_mul_cancel₀ z hL.ne'
  obtain ⟨hp,hg⟩ := he n (by omega) t ht ht'
  rw [le_div_iff₀ (by positivity)]
  unfold D
  rcases le_total (n*t*B w n) 1 with hx|hx
  · have hk := pair_exp_lower hw hn₂ (d := n*t) (by positivity) le_rfl hx hc hp
    rw [show n*t*T w n = z by rw [← et,scale]; ring,et] at hk
    have hs : |phi w n z| * z^2 ≤ (2/c)^2 := by
      apply le_trans _ hk
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide : 2 ≤ 4)) (abs_nonneg _)
    exact (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hs (by positivity)) (by positivity))
  rcases hg with hg|⟨m,hg,hm⟩
  · have hk := dispersed hw hn₂ ht ht' ha hg
    rw [et] at hk
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) hk) (by positivity)
  have hk := clustered hw hr hn₂ ht ht' hx hc hp hg hm
  rw [et] at hk
  exact le_add_of_nonneg_of_le (by positivity) hk

#print axioms near_envelope
end A403329Cofinite