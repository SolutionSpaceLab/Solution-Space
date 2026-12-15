import A403329CofiniteNonconcentratedSample

/-! The real initial cell fixes the lift, while all sampled cells are circular. -/
noncomputable section
namespace A403329Cofinite
namespace MultiArc

variable {n g q J D C R : ℕ} {w : Weight} {u v W : ℝ}

/-- Initial bin, residue, center digits, tags, and packed exception digits. -/
abbrev Code (n g q J D C : ℕ) :=
  Fin (2*D*C) × Fin q × (Fin J → Fin D) ×
    (Fin (n/q+1) → Option (Fin J)) × (Fin (n/g/q) → Fin D)

def Fits (w : Weight) (W : ℝ) (hD : 0 < D) (c : Code n g q J D C) (u : ℝ) : Prop :=
  |u| ≤ 1/2 ∧ ⌊(u+1)*D*C⌋₊ = c.1.val ∧
  ∃ ξ : Fin J → ℝ, (∀ j, arcDigit hD (ξ j) = c.2.2.1 j) ∧
    Record hD (angles w n u) ξ (W/n) c.2.1 c.2.2.2.1 c.2.2.2.2

theorem fits_exists (hg : 0 < g) (hq : 0 < q) (hD : 0 < D) (hC : 0 < C)
    (hu : |u| ≤ 1/2) (hc : Covers (angles w n u) J W (1/(g:ℝ))) :
    ∃ c : Code n g q J D C, Fits w W hD c u := by
  obtain ⟨ξ,E,he,ha⟩ := (covers_one_div_iff hg _ _ _).mp hc
  obtain ⟨r,t,l,hr⟩ := record_exists hD hq E he ha
  obtain ⟨hl,hu'⟩ := abs_le.mp hu
  have h : ⌊(u+1)*D*C⌋₊ < 2*D*C := by
    have hx : 0 ≤ u+1 := by linarith
    rw [Nat.floor_lt (by positivity)]
    push_cast
    exact mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by linarith) (by positivity)) (by positivity)
  exact ⟨(⟨_,h⟩,r,fun j => arcDigit hD (ξ j),t,l),hu,rfl,ξ,fun _ => rfl,hr⟩

theorem fits_span (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n)
    (hW : 0 ≤ W) (hC : b w 1 = C) {hD : 0 < D} {c : Code n g q J D C}
    (he : 2*(W/n) + 1/(D:ℝ) ≤ 1/(4*(R:ℝ)^q))
    (hu : Fits w W hD c u) (hv : Fits w W hD c v) :
    |u-v| * B w n ≤ 1/2 := by
  obtain ⟨hu,hk,ξ,hξ,hx⟩ := hu
  obtain ⟨hv,hl,ζ,hζ,hy⟩ := hv
  apply sampled_half_turn hw hr hn c.2.1
  · have h₁ : 0 ≤ u+1 := by linarith [(abs_le.mp hu).1]
    have h₂ : 0 ≤ v+1 := by linarith [(abs_le.mp hv).1]
    have h := same_bin (by positivity) (by positivity) (hk.trans hl.symm)
    rw [show (u+1)*D*C-(v+1)*D*C = (u-v)*C*(D:ℝ) by ring,
      abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at h
    rw [hC]
    exact ((le_div_iff₀ (by positivity : (0:ℝ) < D)).mpr h).trans
      ((le_add_of_nonneg_left (by positivity)).trans he)
  · intro i hi
    rw [sub_mul]
    exact (record_close hx hy (fun j => (hξ j).trans (hζ j).symm)
      (div_nonneg hW (Nat.cast_nonneg _)) i hi).trans he

theorem code_card (n g q J D C : ℕ) :
    Fintype.card (Code n g q J D C) =
      (2*D*C) * (q * (D^J * ((J+1)^(n/q+1) * D^(n/g/q)))) := by
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin]

end MultiArc
#print axioms MultiArc.fits_exists
#print axioms MultiArc.fits_span
#print axioms MultiArc.code_card
end A403329Cofinite
