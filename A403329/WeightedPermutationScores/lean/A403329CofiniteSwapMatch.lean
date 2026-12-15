import A403329CofiniteSwapDamping

/-! Greedy choice of disjoint heavy edges. Costs are counted on ordered pairs. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

def arcSum (θ : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, edgeCost n (θ i - θ j)

variable {θ : Fin n → ℝ} {s : Finset (Fin n)} {v : ℝ}

theorem arcSum_nn (θ : Fin n → ℝ) (s : Finset (Fin n)) : 0 ≤ arcSum θ s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nn _ _

private theorem total_cap (hv : 0 ≤ v) {f : Fin n → ℝ} (h : ∀ i ∈ s, f i ≤ v) :
    ∑ i ∈ s, f i ≤ (n:ℝ)*v := by
  have a : s.card ≤ n := by simpa using card_le_univ s
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a) hv

private theorem erase_cost (hv : 0 ≤ v) (h : ∀ i ∈ s, ∀ j ∈ s, edgeCost n (θ i-θ j) ≤ v)
    {a : Fin n} (ha : a ∈ s) : arcSum θ s ≤ arcSum θ (s.erase a) + 2*n*v := by
  have h1 := total_cap hv (h a ha)
  have h2 : ∑ i ∈ s.erase a, edgeCost n (θ i-θ a) ≤ n*v :=
    total_cap hv (fun i hi => h i (mem_of_mem_erase hi) a ha)
  have he : arcSum θ s =
      arcSum θ (s.erase a) + (∑ i ∈ s.erase a, edgeCost n (θ i-θ a)) +
      ∑ j ∈ s, edgeCost n (θ a-θ j) := by
    unfold arcSum
    rw [← sum_erase_add _ _ ha, ← sum_add_distrib]
    exact congrArg (· + _) (sum_congr rfl fun i _ => (sum_erase_add _ _ ha).symm)
  linarith only [he,h1,h2]

private theorem max_cost (hs : s.Nonempty) (θ : Fin n → ℝ) :
    ∃ i ∈ s, ∃ j ∈ s, let v := edgeCost n (θ i-θ j)
                      arcSum θ s ≤ (n:ℝ)^2*v ∧
                      arcSum θ s ≤ arcSum θ ((s.erase i).erase j) + 4*n*v := by
  obtain ⟨⟨i,j⟩,hij,hm⟩ := exists_max_image (s ×ˢ s)
    (fun a => edgeCost n (θ a.1-θ a.2)) (hs.product hs)
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  let v := edgeCost n (θ i-θ j)
  have hv : 0 ≤ v := edge_nn _ _
  have h (a : Fin n) (ha : a ∈ s) (b : Fin n) (hb : b ∈ s) :
      edgeCost n (θ a-θ b) ≤ v := hm (a,b) (mem_product.mpr ⟨ha,hb⟩)
  refine ⟨i,hi,j,hj,?_,?_⟩
  · rw [sq,mul_assoc]
    exact total_cap (by positivity : 0 ≤ (n:ℝ)*v) (fun a ha => total_cap hv (h a ha))
  have e₁ := erase_cost hv h hi
  by_cases he : j = i
  · subst j
    rw [erase_idem]
    change arcSum θ s ≤ _ + 4*n*v
    linarith only [e₁,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hv]
  have e₂ := erase_cost (θ := θ) (s := s.erase i) hv
    (fun a ha b hb => h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    (mem_erase.mpr ⟨he,hj⟩)
  change arcSum θ s ≤ _ + 4*n*v
  linarith only [e₁,e₂]

private theorem step_cost {N k S T : ℝ} (hn : 0 < N) (hk : 0 ≤ k) (hk' : 32*k ≤ N)
    (hv : 0 ≤ v) (he : S ≤ N^2*v) (ht : S ≤ T + 4*N*v) :
    -v/48 + -(k*T)/(64*N^2) ≤ -((k+1)*S)/(64*N^2) := by
  rw [← le_sub_iff_add_le,← sub_div,le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left ht hk,
    mul_le_mul_of_nonneg_right hk' (show 0 ≤ N*v by positivity),
    mul_nonneg (sq_nonneg N) hv]

theorem damp_matching (hn : 64 ≤ n) (θ : Fin n → ℝ) (k : ℕ)
    (hs : 15*n + 32*k ≤ 16*s.card) :
    Damps θ s (exp (-(k*arcSum θ s)/(64*(n:ℝ)^2))) := by
  induction k generalizing s with
  | zero => simpa using damp_trivial θ s
  | succ k ih =>
    have hcard : s.card ≤ n := by simpa using card_le_univ s
    obtain ⟨i,hi,j,hj,he,ht⟩ := max_cost (card_pos.mp (show 0 < s.card by omega)) θ
    by_cases hij : i = j
    · subst j
      have hz : edgeCost n (θ i-θ i) = 0 := by
        rw [sub_self,edgeCost,arcDist_eq (by norm_num)]
        norm_num
      rw [hz,mul_zero] at he
      rw [le_antisymm he (arcSum_nn _ _)]
      simpa using damp_trivial θ s
    have hi' := card_erase_add_one hi
    have hj' := card_erase_add_one (mem_erase.mpr ⟨Ne.symm hij,hj⟩)
    have hrec := ih (s := (s.erase i).erase j) (by omega)
    apply (damp_pair hn hi hj hij (by omega) hrec (exp_pos _).le).mono
    rw [← exp_add,Nat.cast_succ]
    exact exp_le_exp.mpr (step_cost (by positivity) (Nat.cast_nonneg _)
      (by exact_mod_cast (show 32*k ≤ n by omega)) (edge_nn _ _) he ht)

theorem damp_univ (hn : 64 ≤ n) (θ : Fin n → ℝ) :
    Damps θ univ (exp (-(1/4096:ℝ)*(arcSum θ univ/(2*n)))^2) := by
  have h := damp_matching (s := univ) hn θ (n/32) (by
    rw [card_univ,Fintype.card_fin]; omega)
  apply h.mono
  rw [sq (exp _),← exp_add]
  apply exp_le_exp.mpr
  have hk : (n:ℝ) ≤ 64*↑(n/32) := by exact_mod_cast (show n ≤ 64*(n/32) by omega)
  have hp : (0:ℝ) < n := by positivity
  rw [show -(1/4096:ℝ)*(arcSum θ univ/(2*n)) + -(1/4096:ℝ)*(arcSum θ univ/(2*n)) =
      -((n:ℝ)*arcSum θ univ/64)/(64*(n:ℝ)^2) by field_simp; ring,
    div_le_div_iff_of_pos_right (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hk (arcSum_nn θ univ)]

#print axioms damp_matching
#print axioms damp_univ
end A403329Cofinite
