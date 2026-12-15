import A403329CofiniteC
import A403329CofiniteD
import A403329CofinitePeak

/-! The central mixture argument, specialization to the permanent, and
kernel dependency checks for the main results. -/
noncomputable section
namespace A403329Cofinite
open Filter Finset
open scoped Topology

def box (x L : ℝ) : ℝ := if 2*|x| < L then 1/L else 0

/-- Weak input for Lemma 2: finite probability mixtures approximating
the value at x and the two relevant moments of the full interval length.
No uniformity in x or rate is needed for this implication. -/
structure Mix (x y : ℝ) where
  size : ℕ → ℕ
  len : ℕ → ℕ → ℝ
  wt : ℕ → ℕ → ℝ
  len_nonneg : ∀ k i, 0 ≤ len k i
  wt_nonneg : ∀ k i, 0 ≤ wt k i
  norm : ∀ k, ∑ i ∈ range (size k), wt k i = 1
  m4 : ℝ
  fourth_le : m4 ≤ 5/3
  second : Tendsto (fun k => ∑ i ∈ range (size k), wt k i * len k i^2) atTop (𝓝 1)
  fourth : Tendsto (fun k => ∑ i ∈ range (size k), wt k i * len k i^4) atTop (𝓝 m4)
  value : Tendsto (fun k => ∑ i ∈ range (size k), wt k i * box x (len k i)) atTop (𝓝 y)

theorem box_bound {x r L : ℝ} (hx : |x| ≤ r) (hr : r < 1/2) (hl : 0 ≤ L) :
    L^2 ≤ 4*r^2 + (1-4*r^2)/4 * L^4 + (2/Real.sqrt (1-4*r^2))^3 * box x L := by
  have h0 := (abs_nonneg x).trans hx
  have hs : 0 < 1-4*r^2 := by nlinarith
  let t := Real.sqrt (1-4*r^2)
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hk : 0 ≤ box x L := by unfold box; split <;> positivity
  have he : 0 ≤ (2/t)^3 * box x L := by positivity
  have ha : 0 ≤ (1-4*r^2)/4 * L^4 := by positivity
  change L^2 ≤ 4*r^2 + (1-4*r^2)/4 * L^4 + (2/t)^3 * box x L
  rcases le_or_gt L (2*r) with h|h
  · nlinarith
  rcases le_or_gt L (2/t) with hm|hm
  · have hp : 0 < L := by linarith
    rw [box,if_pos (by linarith : 2*|x| < L),← mul_div_assoc,mul_one]
    have hc : L^2 ≤ (2/t)^3 / L := by
      rw [le_div_iff₀ hp,← pow_succ]
      exact pow_le_pow_left₀ hl hm _
    nlinarith only [hc,ha,sq_nonneg r]
  have hh := (div_lt_iff₀ ht).mp hm
  have ht2 : t^2 = 1-4*r^2 := Real.sq_sqrt hs.le
  have hb : 4 ≤ L^2 * (1-4*r^2) := by
    rw [← ht2,← mul_pow]
    nlinarith
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg L),he,sq_nonneg r]

theorem mixture_lower {x y r : ℝ} (m : Mix x y) (hx : |x| ≤ r) (hr : r < 1/2) :
    lower r ≤ y := by
  let s := 1-4*r^2
  let t := Real.sqrt s
  have h0 := (abs_nonneg x).trans hx
  have hs : 0 < s := by unfold s; nlinarith
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hu : 1 ≤ 4*r^2 + s/4*m.m4 + (2/t)^3*y := by
    have hlim := ((tendsto_const_nhds (x := 4*r^2)).add
      (m.fourth.const_mul (s/4))).add (m.value.const_mul ((2/t)^3))
    apply le_of_tendsto_of_tendsto m.second hlim
    apply Eventually.of_forall
    intro k
    have hb := Finset.sum_le_sum (s := range (m.size k)) fun i _ =>
      mul_le_mul_of_nonneg_left (box_bound hx hr (m.len_nonneg k i)) (m.wt_nonneg k i)
    have he (i : ℕ) : m.wt k i * (4*r^2 + (1-4*r^2)/4 * m.len k i^4 +
        (2/Real.sqrt (1-4*r^2))^3 * box x (m.len k i)) =
        4*r^2 * m.wt k i + s/4*(m.wt k i * m.len k i^4) +
        (2/t)^3*(m.wt k i * box x (m.len k i)) := by dsimp [t,s]; ring
    simp_rw [he, sum_add_distrib, ← mul_sum, m.norm, mul_one] at hb
    exact hb
  have hm := mul_le_mul_of_nonneg_left m.fourth_le hs.le
  have hl : s/2 ≤ (2/t)^3*y := by
    have e : s = 1-4*r^2 := rfl
    linarith only [hu,hm,hs,e]
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  have ht3 : t^3 = s*t := by rw [pow_succ,show t^2 = s from Real.sq_sqrt hs.le]
  rw [ht3] at hl
  change s^2 * t / 16 ≤ y
  linarith only [hl]

def MixtureInput (f : ℕ → ℝ → ℝ) :=
  ∃ N, ∀ n ≥ N, ∀ x : ℝ, Nonempty (Mix x (f n x))

theorem density_of_mixture {f : ℕ → ℝ → ℝ} (h : MixtureInput f) : DensityLower f := by
  obtain ⟨N,hN⟩ := h
  intro r _ hr
  exact ⟨N,fun n hn x hx => mixture_lower (hN n hn x).some hx hr⟩

theorem sufficient_from_mix {w : Weight} {R : ℕ} (hw : StrictMono w) (hr : Ratio w R)
    (input : ∀ j, 0 < j → ∀ c, Bezout w j c → ∃ f, LocalLimit w f ∧ MixtureInput f) :
    (Cofinite w ↔ Primitive w) ∧ (Primitive w → Superpoly w) := by
  have ha : AnalyticInput w R := by
    intro _ _ j hj c hc
    obtain ⟨f,hf,hm⟩ := input j hj c hc
    exact ⟨f,hf,density_of_mixture hm⟩
  exact ⟨theoremA hw hr ha,fun hp => theoremA_growth hw hr hp ha⟩

theorem close_limit {x y : Weight} (h : Blocks.Close x y) :
    Tendsto (fun i => (y i:ℝ)/x i) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := h K
  have hk : 0 < (K:ℝ) := (by positivity : 0 < 1/ε).trans hK
  rw [div_lt_iff₀ hε] at hK
  filter_upwards [eventually_ge_atTop N] with i hi
  obtain ⟨hx,hxy,he⟩ := hN i hi
  have a : 0 < (x i : ℝ) := by exact_mod_cast hx
  have b : (x i : ℝ) ≤ y i := by exact_mod_cast hxy
  have c : (K:ℝ)*((y i:ℝ)-x i) ≤ x i := by exact_mod_cast he
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ a).mpr (by simpa))),
    sub_lt_iff_lt_add, div_lt_iff₀ a]
  apply lt_of_mul_lt_mul_left _ hk.le
  linarith only [c,mul_lt_mul_of_pos_right hK a]

theorem D_limits :
    Tendsto (fun i => (Blocks.weights true i:ℝ)/Blocks.weights false i) atTop (𝓝 1) ∧
    Tendsto (fun i => (step (Blocks.weights true) i:ℝ)/step (Blocks.weights false) i) atTop (𝓝 1) :=
  ⟨close_limit Blocks.close_weights, close_limit Blocks.close_steps⟩

open A403329

theorem W_arithmetic : Ratio W 11 ∧ Primitive W := by
  constructor
  · refine ⟨by decide,fun i hi => ?_⟩
    have h := W_mono.monotone hi
    rw [W_one] at h
    norm_num only [base,W_zero,Nat.cast_ofNat]
    linarith only [W_upper i,h]
  apply (primitive_iff W_mono).mpr
  refine ⟨2,by decide,fun i => if i = 1 then 6 else -1,?_⟩
  norm_num [Bezout, sum_range_succ, base]

def muW (d : ℕ) := mass W (d+1) d

theorem stepW (i : ℕ) (hi : 0 < i) : (i:ℤ) < step W i := by
  cases i with
  | zero => omega
  | succ i => exact delta_bound (i+1)

theorem W_stable : IsStable W muW := by
  intro d
  refine ⟨d+1,fun n hn => stable W_mono (by omega : 0 < d+1) (d := (d:ℤ)) ?_ le_rfl hn⟩
  intro i hi
  exact lt_trans (by omega : (d:ℤ) < i) (stepW i (by omega))

theorem matrix_mu {N k d u : ℕ} (hN : 4 ≤ N) (hk : 2*k ≤ N+1)
    (hk' : 0 < k) (hd : (d:ℤ) < Δ k) (hu : u ≤ d) :
    mult N u = muW u := by
  rw [stability hN hk (lt_of_le_of_lt (by omega : (u:ℤ) ≤ d) hd)]
  symm
  refine stable_window W_mono W_stable hk' ?_ u hu
  intro i hi
  have h := hd.trans_le (A403329.delta_mono.monotone hi)
  cases i with
  | zero => omega
  | succ i => exact h

theorem matrix_B {t : ℕ → ℕ} {A Y : ℕ → ℝ} {P : ℕ → ℕ → ℝ}
    (h : Estimate27a muW t A Y P)
    (ht : Tendsto (fun d : ℕ => (t d:ℝ)/Real.log (Real.log d))
      atTop (𝓝 (1/Real.log (2+Real.sqrt 2)))) :
    LogNormal muW muW (2+Real.sqrt 2) ∧ LogNormal muW (peak muW) (2+Real.sqrt 2) :=
  theoremB_of_27a h ht

#print axioms reverse_score
#print axioms parts
#print axioms necessary
#print axioms primitive_iff
#print axioms finite_iff_steps
#print axioms estimate
#print axioms chain
#print axioms theoremA
#print axioms theoremA_growth
#print axioms sufficient_from_mix
#print axioms window29
#print axioms theoremC
#print axioms theoremD
#print axioms D_limits
#print axioms peak_transfer
#print axioms theoremB_of_27a
#print axioms W_arithmetic
#print axioms matrix_mu
#print axioms matrix_B
end A403329Cofinite
