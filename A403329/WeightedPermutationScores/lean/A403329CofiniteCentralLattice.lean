import A403329CofiniteCentralInterval

/-! Recover the actual point probabilities in a short interval. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {n R : ℕ} {h : ℝ}

def sites (m : ℤ) (t : ℝ) : Finset ℤ := Icc (m-⌊t⌋) (m+⌊t⌋)

theorem sites_mem (k m : ℤ) (t : ℝ) : k ∈ sites m t ↔ |(k:ℝ)-m| ≤ t := by
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.le_floor, sites, mem_Icc, abs_le]
  omega

theorem sites_card (m : ℤ) {t : ℝ} (ht : 2 ≤ t) :
    ((sites m t).card : ℝ) ≤ 5/2*t := by
  have h : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr (by linarith)
  rw [sites, Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le t]

theorem window_sum (hw : StrictMono w) (hn : 2 ≤ n) (m : ℤ) (h : ℝ) :
    windowProb w n (argument w n m) h =
      ∑ k ∈ sites m (h*scale w n), probZ w n k := by
  simp_rw [probZ_shuffle, ← sum_div]
  unfold windowProb
  rw [sum_comm (s := sites m (h*scale w n))]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  have he : argument w n (lattice w n p) - argument w n m =
      ((lattice w n p:ℝ)-m)/scale w n := by
    unfold argument
    rw [← sub_div]
    ring
  simp only [hit_eq,he,abs_div,abs_of_pos (scale_pos hw hn),div_le_iff₀ (scale_pos hw hn),
    ← sites_mem, sum_ite_eq]

theorem scale_linear (hw : StrictMono w) (hn : 2 ≤ n) : (n:ℝ)/2 ≤ scale w n := by
  have hb : 1 ≤ b w (n-1) := by
    have := hw (show 0 < n-1 by omega)
    unfold b
    exact_mod_cast (show 1 ≤ base w (n-1) by unfold base; omega)
  have ht : 1/2 ≤ T w n := by nlinarith [T_lower w hn, T_nn w n]
  rw [scale,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem window_sites (hw : StrictMono w) (R : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      ∃ N ≥ 2, ∀ n ≥ N, 2 ≤ h*scale w n ∧ ∀ m : ℤ, |argument w n m| ≤ radius R →
        11*h*lower (radius R)/8 ≤ ∑ k ∈ sites m (h*scale w n), probZ w n k := by
  obtain ⟨δ,hd,hd'⟩ := window_lower hw R
  refine ⟨δ,hd,fun h hh hδ => ?_⟩
  obtain ⟨N,hN,hle⟩ := hd' h hh hδ
  obtain ⟨K,hK⟩ := exists_nat_gt (4/h)
  refine ⟨N+K,by omega,fun n hn => ⟨?_,fun m hm => ?_⟩⟩
  · have hk : 4/h < (n:ℝ) := hK.trans_le (by exact_mod_cast (show K ≤ n by omega))
    rw [div_lt_iff₀ hh] at hk
    linarith only [hk,mul_le_mul_of_nonneg_left (scale_linear hw (by omega : 2 ≤ n)) hh.le]
  rw [← window_sum hw (by omega)]
  exact hle n (by omega) _ hm

theorem good_site (hw : StrictMono w) (hn : 2 ≤ n)
    (ht : 2 ≤ h*scale w n) (m : ℤ)
    (hs : 11*h*lower (radius R)/8 ≤ ∑ k ∈ sites m (h*scale w n), probZ w n k) :
    ∃ k ∈ sites m (h*scale w n), 11*lower (radius R)/20 ≤ scale w n*probZ w n k := by
  have hL := scale_pos hw hn
  have hc := lower_pos R
  by_contra! hall
  have hm : m ∈ sites m (h*scale w n) := (sites_mem _ _ _).mpr (by simp; linarith)
  have hb := sum_lt_sum_of_nonempty (s := sites m (h*scale w n)) ⟨m,hm⟩ hall
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hb
  have hu := mul_le_mul_of_nonneg_right (sites_card m ht)
    (show 0 ≤ 11*lower (radius R)/20 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hs hL.le,hb,hu]

#print axioms window_sum
#print axioms window_sites
#print axioms good_site
end A403329Cofinite