import A403329CofiniteDispersedGram

/-! Bound the permanent on the residual set by the product of absolute row sums. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ} {s : Finset (Fin n)} {θ : Fin n → ℝ} {τ W : ℝ}

theorem sum_perm_prod_le {α : Type} [Fintype α] [DecidableEq α]
    (f : α → α → ℝ) (hf : ∀ i j, 0 ≤ f i j) {B : ℝ} (hrow : ∀ i, ∑ j, f i j ≤ B) :
    ∑ r : Equiv.Perm α, ∏ i, f i (r i) ≤ B ^ Fintype.card α := by
  apply (sum_perm_le_functions (fun x => ∏ i, f i (x i))
    (fun x => prod_nonneg fun i _ => hf i (x i))).trans
  rw [← Fintype.prod_sum (κ := fun _ => α) f]
  have h := prod_le_prod (s := univ)
    (fun i _ => sum_nonneg fun j _ => hf i j) (fun i _ => hrow i)
  simpa only [prod_const, card_univ] using h

theorem sum_subtype_perm_prod_le (s : Finset (Fin n)) (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (hu : ∀ i j, f i j ≤ n) {B : ℝ}
    (hrow : ∀ i, ∑ j ∈ s, f i j ≤ B) :
    ∑ r : Equiv.Perm s, ∏ i, f i (Equiv.Perm.ofSubtype r i) ≤
      (n:ℝ)^(n-s.card) * B^s.card := by
  let g (i j : s) := f i j
  have hs : ∑ r : Equiv.Perm s, ∏ i, g i (r i) ≤ B^s.card := by
    have h (i : s) : ∑ j, g i j ≤ B := by
      unfold g
      rw [sum_coe_sort s (f i)]
      exact hrow i
    simpa using sum_perm_prod_le g (fun i j => hf i j) h
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun r _ => ?_
  let F (i : Fin n) := f i (Equiv.Perm.ofSubtype r i)
  have hin : ∏ i ∈ s, F i = ∏ i, g i (r i) := by
    rw [← prod_coe_sort s F]
    simp only [F, g, Equiv.Perm.ofSubtype_apply_coe]
  have hout : ∏ i ∈ sᶜ, F i ≤ (n:ℝ)^(n-s.card) := by
    have h := prod_le_prod (s := sᶜ) (f := F) (g := fun _ => (n:ℝ))
      (fun i _ => hf i _) (fun i _ => hu i _)
    simpa only [prod_const, card_compl, Fintype.card_fin] using h
  change ∏ i, F i ≤ _
  rw [← prod_mul_prod_compl s F, hin, mul_comm]
  exact mul_le_mul_of_nonneg_right hout (prod_nonneg fun i _ => hf i _)

theorem symPhase_energy (hn : 0 < n) (hτ : 0 < τ) (hW : 1/τ ≤ W)
    (hs : ∀ c : ℝ, ((s ∩ arcSet θ c (W/n)).card : ℝ) ≤ τ*n) :
    ∑ x, ‖symPhase θ s x‖^2 ≤
      s.card.factorial * ((n:ℝ)^(n-s.card) * (2*τ*(n:ℝ)^2)^s.card) := by
  apply (symPhase_gram θ s).trans
  have h (q : Equiv.Perm s) :
      ∑ r : Equiv.Perm s, ∏ i,
        ‖turnKernel n (θ (Equiv.Perm.ofSubtype r i) - θ (Equiv.Perm.ofSubtype q i))‖ ≤
        (n:ℝ)^(n-s.card) * (2*τ*(n:ℝ)^2)^s.card :=
    sum_subtype_perm_prod_le s
      (fun i j => ‖turnKernel n (θ j - θ (Equiv.Perm.ofSubtype q i))‖)
      (fun _ _ => norm_nonneg _) (fun _ _ => turnKernel_le n _)
      (fun i => sparse_row hn hτ hW hs (Equiv.Perm.ofSubtype q i))
  apply (sum_le_sum (fun q _ => h q)).trans
  simp [Fintype.card_perm, nsmul_eq_mul]

#print axioms sum_perm_prod_le
#print axioms sum_subtype_perm_prod_le
#print axioms symPhase_energy
end A403329Cofinite
