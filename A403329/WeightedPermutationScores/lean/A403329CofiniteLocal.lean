import A403329CofiniteCenter

noncomputable section
namespace A403329Cofinite
open A403329 Finset

/-- Probability on the full alphabet, with sigma from (3). -/
def probZ (w : Weight) (n : ℕ) (m : ℤ) : ℝ :=
  ((witnesses n (dot w n) m).card : ℝ) / (perms n).card
def argument (w : Weight) (n : ℕ) (m : ℤ) : ℝ :=
  ((m : ℝ) - ((n : ℝ)-1)/2 * total w n) / scale w n
def lower (r : ℝ) := (1-4*r^2)^2 * Real.sqrt (1-4*r^2) / 16

/-- The no-deletion clause of (6). f is a parameter, shared with (7). -/
def LocalLimit (w : Weight) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℤ,
    |scale w n * probZ w n m - f n (argument w n m)| < ε

def DensityLower (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1/2 → ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ, |x| ≤ r → lower r ≤ f n x

/-- Explicit analytic input requested only for strictly increasing weights,
a global integral bound and a finite witness (5). -/
def AnalyticInput (w : Weight) (R : ℕ) : Prop :=
  StrictMono w → Ratio w R → ∀ j, 0 < j → ∀ c, Bezout w j c →
    ∃ f, LocalLimit w f ∧ DensityLower f

variable {w : Weight} {n N R : ℕ} {f : ℕ → ℝ → ℝ} {d : ℤ}

theorem prob_mass (w : Weight) (n : ℕ) (d : ℤ) :
    probZ w n (anchor w n - d) = (mass w n d : ℝ) / n.factorial := by
  have e : witnesses n (dot w n) (anchor w n - d) = witnesses n (score w n) d := by
    ext x
    simp only [witnesses, mem_filter, mem_perms]
    exact and_congr_right fun h => by rw [reverse_score w h]; omega
  rw [probZ, perms_card, e, mass]

theorem lower_pos (R : ℕ) : 0 < lower (radius R) := by
  obtain ⟨h1,h2⟩ := radius_ok R
  have : 0 < 1-4*radius R^2 := by nlinarith
  unfold lower
  positivity

theorem central_argument (hw : StrictMono w) (hn : 2 ≤ n) (hd : Central w R n d) :
    |argument w n (anchor w n - d)| ≤ radius R := by
  have h : (↑(anchor w n - d) : ℝ) - ((n : ℝ)-1)/2 * total w n =
      -((d:ℝ) - center w n) := by rw [Int.cast_sub, center]; ring
  rw [argument,h,abs_div,abs_neg,abs_of_pos (scale_pos hw hn), div_le_iff₀ (scale_pos hw hn)]
  exact hd

/-- (8), in a form that retains the exact constant and starting length. -/
def CountBound (w : Weight) (R N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ d : ℤ, Central w R n d →
    lower (radius R) * n.factorial / (2 * scale w n) ≤ (mass w n d : ℝ)

theorem estimate (hw : StrictMono w) (hN : 2 ≤ N)
    (h6 : ∀ n ≥ N, ∀ m, |scale w n * probZ w n m - f n (argument w n m)| <
      lower (radius R)/2)
    (h7 : ∀ n ≥ N, ∀ x, |x| ≤ radius R → lower (radius R) ≤ f n x) :
    CountBound w R N := by
  intro n hn d hd
  have h := (abs_lt.mp (h6 n hn (anchor w n - d))).1
  have hf := h7 n hn _ (central_argument hw (hN.trans hn) hd)
  rw [prob_mass] at h
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he : lower (radius R)/2 ≤ scale w n * ((mass w n d : ℝ)/n.factorial) := by
    linarith
  rw [← mul_div_assoc, le_div_iff₀ hfac] at he
  have hs := scale_pos hw (hN.trans hn)
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem bound_exists (hw : StrictMono w) (h6 : LocalLimit w f)
    (h7 : DensityLower f) (R : ℕ) : ∃ N ≥ 2, CountBound w R N := by
  obtain ⟨k,hk⟩ := h6 _ (half_pos (lower_pos R))
  obtain ⟨l,hl⟩ := h7 _ (radius_ok R).1 (radius_ok R).2
  exact ⟨2+k+l, by omega, estimate (f := f) hw (by omega)
    (fun n hn => hk n (by omega)) (fun n hn => hl n (by omega))⟩

theorem cover_from (hw : StrictMono w) (hr : Ratio w R) (hN : 2 ≤ N)
    (hc : CountBound w R N) {d : ℕ} (hd : threshold w R N ≤ d) : Present w d := by
  obtain ⟨n,hn,hi⟩ := chain hw hr hN hd
  have low := hc n hn d (by rwa [Int.cast_natCast])
  have hs := scale_pos hw (hN.trans hn)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (0:ℝ) < mass w n d := lt_of_lt_of_le (div_pos (mul_pos (lower_pos R) hf)
    (by positivity)) low
  exact ⟨n,by omega,mass_pos.mp (by exact_mod_cast hp)⟩

theorem theoremA (hw : StrictMono w) (hr : Ratio w R) (analytic : AnalyticInput w R) :
    Cofinite w ↔ Primitive w := by
  refine ⟨necessary, fun hp => ?_⟩
  obtain ⟨j,hj,c,hc⟩ := (primitive_iff hw).mp hp
  obtain ⟨f,h6,h7⟩ := analytic hw hr j hj c hc
  obtain ⟨N,hN,hb⟩ := bound_exists hw h6 h7 R
  exact ⟨threshold w R N,fun _ => cover_from hw hr hN hb⟩

/-- A bound valid only in the tail can be enlarged to a global integer bound. -/
theorem promote_ratio (hw : StrictMono w) (k R : ℕ)
    (hr : ∀ i, k ≤ i → base w (i+1) ≤ (R : ℤ) * base w i) :
    ∃ S, Ratio w S := by
  refine ⟨max (max R 2) (base w k).toNat, le_max_of_le_left (le_max_right _ _), ?_⟩
  intro i hi
  have hp : 0 < base w i := sub_pos.mpr (hw hi)
  rcases le_total k i with h|h
  · exact (hr i h).trans (mul_le_mul_of_nonneg_right (by omega) hp.le)
  by_cases he : i = k
  · exact (hr i (by omega)).trans (mul_le_mul_of_nonneg_right (by omega) hp.le)
  have hb : base w (i+1) ≤ base w k := sub_le_sub_right (hw.monotone (by omega)) _
  exact hb.trans (le_trans (by omega : base w k ≤ (↑(max (max R 2) (base w k).toNat) : ℤ))
    (le_mul_of_one_le_right (by positivity) (by omega)))

end A403329Cofinite
