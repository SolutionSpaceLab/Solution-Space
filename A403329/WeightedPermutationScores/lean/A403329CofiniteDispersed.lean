import A403329CofiniteDispersedBound

/-! Formula (13), standard labels 0,...,n-1. Parameters precede weights and frequencies. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {n J : ℕ} {u W γ τ R : ℝ}

def dispersedTau (R γ : ℝ) : ℝ := γ * (2*R)^(-(4/γ)) / 32

def dispersedJ (R γ : ℝ) : ℕ := ⌈1 / dispersedTau R γ⌉₊

theorem dispersedTau_pos (hR : 2 ≤ R) (hγ : 0 < γ) : 0 < dispersedTau R γ := by
  have hr : 0 < R := by linarith
  unfold dispersedTau
  positivity

theorem dispersedJ_pos (hR : 2 ≤ R) (hγ : 0 < γ) : 1 ≤ dispersedJ R γ :=
  Nat.ceil_pos.mpr (div_pos zero_lt_one (dispersedTau_pos hR hγ))

/-- A free threshold satisfying the numerical decay condition. -/
theorem phi_formula13_of_params (hR : 2 ≤ R) (hγ : 0 < γ) (hτ : 0 < τ)
    (hsmall : 6*τ/γ ≤ (2*R)^(-(4/γ))) (hJ : 1 ≤ (J:ℝ)*τ) (hW : 1/τ ≤ W)
    (hn : 2 ≤ n) (hc : ¬ Covers (angles w n u) J W γ) :
    |phi w n (u*scale w n)| * (2*R)^n ≤ 1 := by
  obtain ⟨k, hk, _, h⟩ := phi_not_covers_sq hn hγ hτ hJ hW hc
  exact dispersed_decay (by linarith) (abs_nonneg _) hγ hτ hk.le hsmall h

/-- The manuscript's tau and ceiling, with arbitrary larger J also allowed. -/
theorem phi_formula13 (hR : 2 ≤ R) (hγ : 0 < γ) (hJ : dispersedJ R γ ≤ J)
    (hW : 1 / dispersedTau R γ ≤ W) (hn : 2 ≤ n)
    (hc : ¬ Covers (angles w n u) J W γ) :
    |phi w n (u*scale w n)| * (2*R)^n ≤ 1 := by
  have ht := dispersedTau_pos hR hγ
  have hj : 1 ≤ (J:ℝ)*dispersedTau R γ :=
    (div_le_iff₀ ht).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hJ))
  have hs : 6*dispersedTau R γ/γ ≤ (2*R)^(-(4/γ)) := by
    rw [div_le_iff₀ hγ]
    have h : 0 < γ * (2*R)^(-(4/γ)) := by
      have hr : 0 < R := by linarith
      positivity
    unfold dispersedTau
    linarith only [h]
  exact phi_formula13_of_params hR hγ ht hs hj hW hn hc

theorem formula13_dichotomy (hR : 2 ≤ R) (hγ : 0 < γ)
    (hW : 1 / dispersedTau R γ ≤ W) (hn : 2 ≤ n) (w : Weight) (u : ℝ) :
    Covers (angles w n u) (dispersedJ R γ) W γ ∨
      |phi w n (u*scale w n)| * (2*R)^n ≤ 1 :=
  or_iff_not_imp_left.mpr (phi_formula13 hR hγ le_rfl hW hn)

/-- Exact integer budget for the next covering argument. -/
theorem covers_one_div_iff {g : ℕ} (hg : 0 < g) (θ : Fin n → ℝ) (J : ℕ) (W : ℝ) :
    Covers θ J W (1/(g:ℝ)) ↔
      ∃ ξ : Fin J → ℝ, ∃ E : Finset (Fin n), E.card ≤ n/g ∧
        ∀ i, i ∉ E → ∃ a, arcDist (θ i - ξ a) ≤ W/n := by
  have he (E : Finset (Fin n)) : (E.card:ℝ) ≤ 1/(g:ℝ)*n ↔ E.card ≤ n/g := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), Nat.le_div_iff_mul_le hg]
    norm_cast
  simp only [Covers, he]

/-- Uniform choice of J for every weight, width, length and frequency. -/
theorem formula13_nat {g R : ℕ} (hg : 4 ≤ g) (hR : 2 ≤ R) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ W : ℝ, (J:ℝ) ≤ W → ∀ n : ℕ, 2 ≤ n →
      ∀ (w : Weight) (u : ℝ), Covers (angles w n u) J W (1/(g:ℝ)) ∨
        |phi w n (u*scale w n)| * (2*(R:ℝ))^n ≤ 1 := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have hg' : 0 < g := by omega
  have hγ : 0 < 1/(g:ℝ) := by positivity
  refine ⟨dispersedJ R (1/(g:ℝ)), dispersedJ_pos hr hγ, ?_⟩
  intro W hW n hn w u
  exact formula13_dichotomy hr hγ ((Nat.le_ceil _).trans hW) hn w u

#print axioms dispersedTau_pos
#print axioms dispersedJ_pos
#print axioms phi_formula13_of_params
#print axioms phi_formula13
#print axioms formula13_dichotomy
#print axioms covers_one_div_iff
#print axioms formula13_nat
end A403329Cofinite
