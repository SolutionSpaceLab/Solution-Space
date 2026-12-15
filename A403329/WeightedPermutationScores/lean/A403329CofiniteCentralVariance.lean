import A403329CofiniteCentralPerm

/-! Second moment on a finite permutation orbit. All sums are unnormalised. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {n : ℕ}

private def cross (e : Fin n → ℝ) (i j : Fin n) :=
  ∑ p : Shuffle n, e (p i) * e (p j)

private theorem cross_invariant (e : Fin n → ℝ) (q : Shuffle n) (i j : Fin n) :
    cross e (q i) (q j) = cross e i j :=
  Equiv.sum_comp (Equiv.mulRight q) (fun p : Shuffle n => e (p i) * e (p j))

private theorem exchange (e : Fin n → ℝ) (hn : 2 ≤ n) :
    ∃ G H : ℝ, ∀ i j, cross e i j = H + (if j = i then G-H else 0) := by
  let s : Fin n := ⟨0, by omega⟩
  let t : Fin n := ⟨1, by omega⟩
  have hst : s ≠ t := by simp [s,t]
  refine ⟨cross e s s, cross e s t, fun i j => ?_⟩
  let p : Shuffle n := Equiv.swap s i
  have hp : p s = i := Equiv.swap_apply_left _ _
  by_cases h : j = i
  · rw [if_pos h, h, ← cross_invariant e p s s, hp]
    ring
  let q : Shuffle n := Equiv.swap (p t) j
  have hq : q i = i := Equiv.swap_apply_of_ne_of_ne
    (by rw [← hp]; exact p.injective.ne hst) (Ne.symm h)
  have hq' : q (p t) = j := Equiv.swap_apply_left _ _
  rw [if_neg h, add_zero, ← cross_invariant e p s t, ← cross_invariant e q (p s) (p t),
    hp,hq,hq']

theorem shuffle_sq (hn : 2 ≤ n) (a e : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (ha₂ : ∑ i, a i ^ 2 = 1) :
    ((n:ℝ)-1) * (∑ p : Shuffle n, (∑ i, a i * e (p i))^2) ≤
      n.factorial * ∑ i, e i ^ 2 := by
  obtain ⟨G,H,h⟩ := exchange e hn
  have diag : (n:ℝ)*G = n.factorial * ∑ i, e i ^ 2 := by
    calc
      _ = ∑ i, cross e i i := by simp [h, nsmul_eq_mul]
      _ = _ := by
        unfold cross
        rw [sum_comm]
        simp_rw [← sq, Equiv.sum_comp _ (fun j => e j ^ 2)]
        simp [Shuffle, Fintype.card_perm, nsmul_eq_mul]
  have expand (b : Fin n → ℝ) :
      (∑ p : Shuffle n, (∑ i, b i * e (p i))^2) =
        (∑ i, b i) * (∑ i, b i) * H + (∑ i, b i ^ 2) * (G-H) := by
    calc
      _ = ∑ i, ∑ j, b i * b j * cross e i j := by
        simp_rw [sq, sum_mul_sum, cross, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
      _ = _ := by
        simp_rw [h, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
          if_pos (mem_univ _), ← sq, ← sum_mul, ← mul_sum, ← sum_mul]
        ring
  have pos : 0 ≤ ∑ p : Shuffle n, (∑ i, (fun _ : Fin n => (1:ℝ)) i * e (p i))^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [expand] at pos
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one] at pos
  have hn' : (0:ℝ) < n := by positivity
  have hk : 0 ≤ (n:ℝ)*H + (G-H) := nonneg_of_mul_nonneg_right (by linarith only [pos]) hn'
  rw [expand, ha, ha₂, ← diag]
  linarith only [hk]

#print axioms shuffle_sq
end A403329Cofinite