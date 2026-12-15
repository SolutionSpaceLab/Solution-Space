import A403329CofiniteCentralVariance

/-! The sorting permutation is used only pointwise. The cost has a continuous formula. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ}

theorem ordered (u : Fin n → ℝ) : ∃ q : Shuffle n, Monotone (u ∘ q) := by
  let F := fun p : Shuffle n => ∑ i : Fin n, (i.val : ℝ) * u (p i)
  obtain ⟨q,_,hq⟩ := exists_max_image univ F univ_nonempty
  refine ⟨q, monotone_iff_forall_lt.mpr ?_⟩
  intro i j hij
  by_contra! he
  change u (q j) < u (q i) at he
  let p : Shuffle n := Equiv.swap i j
  have d (k : Fin n) :
      (k.val:ℝ)*u (q (p k)) = (k.val:ℝ)*u (q k) +
        (if k = i then (i.val:ℝ)*(u (q j)-u (q i)) else 0) +
        (if k = j then (j.val:ℝ)*(u (q i)-u (q j)) else 0) := by
    by_cases h : k = i
    · subst k; simp [p,hij.ne]; ring
    by_cases h' : k = j
    · subst k; simp [p,h]; ring
    simp [p, Equiv.swap_apply_of_ne_of_ne h h', h, h']
  have hb := hq (p.trans q) (mem_univ _)
  simp only [F, Equiv.trans_apply, d, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hb
  have hi : (i.val : ℝ) < j.val := by exact_mod_cast hij
  linarith only [hb, mul_pos (sub_pos.mpr hi) (sub_pos.mpr he)]

private theorem grid_sq (hn : 0 < n) :
    ∑ i, grid n i ^ 2 = ((n:ℝ)^2-1)/(12*n) := by
  have h : ∑ i : Fin n, (i.val:ℝ)^2 = (n:ℝ)*(n-1)*(2*n-1)/6 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^2) n]
    clear hn
    induction n with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  simp only [grid,div_pow, ← sum_div, sub_sq, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, h, index_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

def dispersion (v : Fin n → ℝ) : ℝ := ∑ i, ∑ j, |v i - v j|

private theorem ordered_sum {v : Fin n → ℝ} (hv : Monotone v) :
    dispersion v = ∑ i, 4*((i.val:ℝ)-((n:ℝ)-1)/2)*v i := by
  induction n with
  | zero => simp [dispersion]
  | succ k ih =>
    let t := Fin.last k
    let u := fun i : Fin k => v i.castSucc
    have hu : Monotone u := fun i j h => hv (Fin.castSucc_le_castSucc_iff.mpr h)
    have h (i : Fin k) : u i ≤ v t := hv (Fin.le_last _)
    have hd : dispersion v =
        dispersion u + (∑ i, (v t-u i)) + ∑ i, (v t-u i) := by
      unfold dispersion
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc (fun j => |v _ - v j|), sum_add_distrib]
      simp only [← show t = Fin.last k from rfl, ← show ∀ i, u i = v i.castSucc from fun _ => rfl,
        abs_of_nonneg (sub_nonneg.mpr (h _)), abs_of_nonpos (sub_nonpos.mpr (h _)),
        neg_sub, sub_self, abs_zero, add_zero]
    rw [hd, ih hu, Fin.sum_univ_castSucc (fun i => 4*((i.val:ℝ)-((↑(k+1):ℝ)-1)/2)*v i)]
    have eq (i : Fin k) :
        4*((i.castSucc.val:ℝ)-((↑(k+1):ℝ)-1)/2)*v i.castSucc =
        4*((i.val:ℝ)-((k:ℝ)-1)/2)*u i - 2*u i := by
      simp [u]; ring
    simp_rw [eq]
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, t, Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring

def rankCost (u : Fin n → ℝ) : ℝ :=
  ((n:ℝ)^2-1)/(12*n) + (∑ i, u i ^ 2) - dispersion u / (2*n)

theorem rank_cost (hn : 0 < n) (u : Fin n → ℝ) (q : Shuffle n) (hq : Monotone (u ∘ q)) :
    ∑ i, (grid n i - u (q i))^2 = rankCost u := by
  have hd : dispersion u = dispersion (u ∘ q) := by
    unfold dispersion
    simp only [Function.comp_apply]
    exact (Equiv.sum_comp q (fun i => ∑ j, |u i-u j|)).symm.trans
      (sum_congr rfl fun i _ => (Equiv.sum_comp q (fun j => |u (q i)-u j|)).symm)
  simp only [rankCost, hd, ordered_sum hq, Function.comp_apply, sub_sq, sum_add_distrib,
    sum_sub_distrib, grid_sq hn, Equiv.sum_comp q (fun i => u i ^ 2)]
  rw [sub_add_eq_add_sub, sum_div]
  congr 1
  exact sum_congr rfl fun i _ => by unfold grid; field_simp; ring

#print axioms ordered
#print axioms rank_cost
end A403329Cofinite