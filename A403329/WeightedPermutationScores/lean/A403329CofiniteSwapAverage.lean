import A403329CofiniteSwapPhase

/-! Unnormalised averages. A multiplier can depend on all previously exposed labels. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

def FreeOn (s : Finset (Fin n)) (f : Shuffle n → ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ p, f (p * Equiv.swap i j) = f p

def energy (f : Shuffle n → ℂ) : ℝ := ∑ p, ‖f p‖^2

def signal (θ : Fin n → ℝ) (f : Shuffle n → ℂ) : ℂ :=
  ∑ p, f p * carrier θ p

theorem energy_nn (f : Shuffle n → ℂ) : 0 ≤ energy f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem signal_sq (θ : Fin n → ℝ) (f : Shuffle n → ℂ) :
    ‖signal θ f‖^2 ≤ (n.factorial:ℝ) * energy f := by
  have h := norm_sum_le (univ : Finset (Shuffle n)) (fun p => f p * carrier θ p)
  simp only [norm_mul,carrier,turn_norm,mul_one] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa [energy, Shuffle, Fintype.card_perm] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ : Shuffle n => (1:ℝ)) (fun p => ‖f p‖)

variable {s : Finset (Fin n)} {f : Shuffle n → ℂ} {i j : Fin n} {θ : Fin n → ℝ}

theorem FreeOn.subset {t : Finset (Fin n)} (hf : FreeOn s f) (ht : t ⊆ s) :
    FreeOn t f := fun a ha b hb => hf a (ht ha) b (ht hb)

theorem signal_swap (hf : FreeOn s f) (hi : i ∈ s) (hj : j ∈ s) (θ : Fin n → ℝ) :
    signal θ (fun p => f p * swapPhase θ i j p) = signal θ f := by
  unfold signal
  conv => rhs; rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
  simp only [Equiv.coe_mulRight,hf i hi j hj,carrier_swap]
  exact sum_congr rfl fun _ _ => by ring

/-- Transfer an estimate averaged over all possible positions for the label at j
to the actual weighted permutation sum. The weight is invariant on s. -/
theorem transfer_swap (hf : FreeOn s f) (hj : j ∈ s) (g : Shuffle n → ℝ)
    {C : ℝ} (hg : ∀ p : Shuffle n, (∑ r ∈ s, g (p * Equiv.swap j r)) ≤ s.card * C) :
    ∑ p, ‖f p‖^2 * g p ≤ energy f * C := by
  have hs : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
  apply le_of_mul_le_mul_left _ hs
  have he (r : Fin n) (hr : r ∈ s) :
      ∑ p, ‖f p‖^2 * g p = ∑ p, ‖f p‖^2 * g (p * Equiv.swap j r) := by
    conv => lhs; rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap j r))]
    simp only [Equiv.coe_mulRight, hf j hj r hr]
  calc
    _ = ∑ _ ∈ s, ∑ p, ‖f p‖^2 * g p := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ r ∈ s, ∑ p, ‖f p‖^2 * g (p * Equiv.swap j r) := sum_congr rfl he
    _ = ∑ p, ‖f p‖^2 * ∑ r ∈ s, g (p * Equiv.swap j r) := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ p, ‖f p‖^2 * (s.card * C) :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hg p) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,energy]; ring

theorem swapPhase_fixed {a b : Fin n} (hai : i ≠ a) (hbi : i ≠ b)
    (haj : j ≠ a) (hbj : j ≠ b) (p : Shuffle n) :
    swapPhase θ i j (p * Equiv.swap a b) = swapPhase θ i j p := by
  simp only [swapPhase, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hai hbi,
    Equiv.swap_apply_of_ne_of_ne haj hbj]

theorem signal_sum {α : Type} (θ : Fin n → ℝ) (t : Finset α)
    (g : α → Shuffle n → ℂ) :
    signal θ (fun p => f p * ∑ j ∈ t, g j p) =
      ∑ j ∈ t, signal θ (fun p => f p * g j p) := by
  simp only [signal, mul_sum, sum_mul]
  rw [sum_comm]

#print axioms signal_sq
#print axioms signal_swap
#print axioms transfer_swap
end A403329Cofinite
