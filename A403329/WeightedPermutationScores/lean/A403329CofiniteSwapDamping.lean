import A403329CofiniteSwapShift

/-! One-pair contraction and a composition rule for disjoint sets of positions. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

def Damps (θ : Fin n → ℝ) (s : Finset (Fin n)) (C : ℝ) : Prop :=
  ∀ f : Shuffle n → ℂ, FreeOn s f →
    ‖signal θ f‖^2 ≤ n.factorial * energy f * C

variable {s t : Finset (Fin n)} {θ : Fin n → ℝ} {f : Shuffle n → ℂ} {i j : Fin n}
  {C D : ℝ}

theorem damp_trivial (θ : Fin n → ℝ) (s : Finset (Fin n)) : Damps θ s 1 := by
  intro f _
  rw [mul_one]
  exact signal_sq _ _

theorem Damps.mono (hc : Damps θ s C) (h : C ≤ D) : Damps θ s D := by
  intro f hf
  exact (hc f hf).trans (mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg _) (energy_nn f)))

theorem Damps.step (ht : Damps θ t D) (hd : 0 ≤ D) {h : ℝ} (hh : 0 < h)
    (hs : ∀ f : Shuffle n → ℂ, FreeOn s f → ∃ g : Shuffle n → ℂ,
      FreeOn t g ∧ signal θ g = (h:ℂ)*signal θ f ∧ energy g ≤ h^2*energy f*C) :
    Damps θ s (C*D) := by
  intro f hf
  obtain ⟨g,hg,he,hg'⟩ := hs f hf
  have e := ht g hg
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,mul_pow] at e
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  apply e.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg'
    (Nat.cast_nonneg _)) hd).trans
  exact le_of_eq (by ring)

def labels (s : Finset (Fin n)) (p : Shuffle n) := s.image fun i => (p i).val

theorem labels_card (s : Finset (Fin n)) (p : Shuffle n) : (labels s p).card = s.card :=
  card_image_of_injective _ (fun _ _ e => p.injective (Fin.ext e))

theorem labels_sub (s : Finset (Fin n)) (p : Shuffle n) : labels s p ⊆ range n := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr (p i).isLt

theorem labels_sum {α : Type} [AddCommMonoid α] (s : Finset (Fin n)) (p : Shuffle n)
    (g : ℕ → α) : ∑ y ∈ labels s p, g y = ∑ r ∈ s, g (p r).val :=
  sum_image (fun _ _ _ _ e => p.injective (Fin.ext e))

private theorem plus_minus (x : ℝ) : ‖1+turn x‖^2 = 4 - ‖turn x-1‖^2 := by
  have h := turn_norm x
  have hs := congrArg (fun t : ℝ => t^2) h
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_im,Complex.one_re] at hs ⊢
  linarith only [hs]

theorem pair_energy (hn : 64 ≤ n) (hf : FreeOn s f) (hj : j ∈ s)
    (hne : i ≠ j) (hs : 15*n ≤ 16*(s.erase i).card) (θ : Fin n → ℝ) :
    energy (fun p => f p * (1 + swapPhase θ i j p)) ≤
      (2:ℝ)^2 * energy f * exp (-(edgeCost n (θ i-θ j))/48) := by
  let E := edgeCost n (θ i-θ j)
  have ht := hf.subset (erase_subset i s)
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hne.symm,hj⟩
  have h : ∀ p : Shuffle n,
      ∑ r ∈ s.erase i, ‖1 + swapPhase θ i j (p * Equiv.swap j r)‖^2 ≤
      (s.erase i).card * (4-E/12) := by
    intro p
    have hb := pool_loss hn _ (labels_sub (s.erase i) p)
      (by rw [labels_card]; exact hs) (θ i-θ j) (p i).val
    rw [labels_sum,labels_card] at hb
    have eq (r : Fin n) (hr : r ∈ s.erase i) :
        ‖1 + swapPhase θ i j (p * Equiv.swap j r)‖^2 =
        4 - ‖turn ((θ i-θ j)*((p r).val - ((p i).val:ℝ))) - 1‖^2 := by
      rw [swapPhase,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne (mem_erase.mp hr).1.symm,plus_minus]
    rw [sum_congr rfl eq,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub]
    exact sub_le_sub_left hb _
  have he := transfer_swap ht hj' (fun p => ‖1 + swapPhase θ i j p‖^2) h
  simp only [energy,norm_mul,mul_pow]
  apply he.trans
  have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (-E/48)) (energy_nn f)
  change energy f * (4-E/12) ≤ 2^2 * energy f * exp (-E/48)
  linarith only [hl]

theorem damp_pair (hn : 64 ≤ n) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (hs : 15*n ≤ 16*(s.erase i).card) (hc : Damps θ ((s.erase i).erase j) C)
    (hp : 0 ≤ C) :
    Damps θ s (exp (-(edgeCost n (θ i-θ j))/48)*C) := by
  apply hc.step hp (by norm_num : (0:ℝ) < 2)
  intro f hf
  refine ⟨fun p => f p * (1 + swapPhase θ i j p),?_,?_,pair_energy hn hf hj hne hs θ⟩
  · intro a ha b hb p
    simp only [mem_erase] at ha hb
    simp only [hf a ha.2.2 b hb.2.2,swapPhase_fixed ha.2.1.symm hb.2.1.symm ha.1.symm hb.1.symm]
  have e := signal_swap hf hi hj θ
  simp only [signal,mul_add, mul_one, add_mul, sum_add_distrib] at e ⊢
  rw [e]
  push_cast
  ring

#print axioms pair_energy
#print axioms damp_pair
end A403329Cofinite
