import A403329CofiniteDensity

/-! A403329 B. Reindex the original list experiment by the reversed permutation. -/
noncomputable section
open Finset A403329
namespace A403329Cofinite
open Density

abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)
variable {n : ℕ} {w : Weight}

private def asShuffle (x : ↥(perms n)) : Shuffle n :=
  let h := sigma_perm (mem_perms.mp x.2)
  Equiv.ofBijective (fun i : Fin n =>
    (⟨sigma n x i, mem_range.mp (h.mapsTo (mem_range.mpr i.isLt))⟩ : Fin n)) (by
      apply Finite.injective_iff_bijective.mp
      intro i j e
      exact Fin.ext (h.injOn (mem_range.mpr i.isLt) (mem_range.mpr j.isLt)
        (congrArg Fin.val e)))

def rowEquiv (n : ℕ) : ↥(perms n) ≃ Shuffle n :=
  Equiv.ofBijective asShuffle (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Shuffle, Fintype.card_perm, perms_card]⟩
    intro x y he
    have hx := mem_perms.mp x.2
    have hy := mem_perms.mp y.2
    apply Subtype.ext
    apply List.ext_getElem (hx.len.trans hy.len.symm)
    intro i hi hj
    have hi' : i < n := hi.trans_eq hx.len
    let j : Fin n := ⟨n-1-i, by omega⟩
    have e : sigma n x j = sigma n y j := congrArg Fin.val (DFunLike.congr_fun he j)
    simp only [sigma, show n-1-j.val = i by dsimp [j]; omega] at e
    have h : idx x i = idx y i := by have := hx.lt hi'; have := hy.lt hi'; omega
    simpa only [idx, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some] using h)

def lattice (w : Weight) (n : ℕ) (p : Shuffle n) : ℤ :=
  ∑ i : Fin n, ((p i).val : ℤ) * base w i

theorem row_lattice (w : Weight) (x : ↥(perms n)) :
    lattice w n (rowEquiv n x) = dot w n x :=
  Fin.sum_univ_eq_sum_range (fun j => (sigma n x j : ℤ) * base w j) n

theorem probZ_shuffle (w : Weight) (n : ℕ) (m : ℤ) :
    probZ w n m = (∑ p : Shuffle n, if lattice w n p = m then (1:ℝ) else 0) /
      n.factorial := by
  rw [← (rowEquiv n).sum_comp]
  simp_rw [row_lattice]
  rw [sum_coe_sort (perms n) (fun x => if dot w n x = m then (1:ℝ) else 0),
    sum_boole, probZ, perms_card]
  rfl

def grid (n : ℕ) (i : Fin n) : ℝ := ((i.val : ℝ) - ((n:ℝ)-1)/2) / n

theorem coeff_sum (w : Weight) (hn : 0 < n) :
    ∑ i : Fin n, coeff w n i = 0 := by
  rw [Fin.sum_univ_eq_sum_range (coeff w n) n]
  simp only [coeff, ← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    total_avg w hn, total, sub_self, zero_div]

theorem index_sum (n : ℕ) :
    ∑ i : Fin n, (i.val : ℝ) = (n:ℝ) * ((n:ℝ)-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)) n]
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

theorem lattice_linear (w : Weight) (p : Shuffle n) :
    linear (coeff w n) n (grid n ∘ p) = argument w n (lattice w n p) := by
  have h := Equiv.sum_comp p (fun i => (i.val : ℝ))
  rw [index_sum] at h
  have hb : (∑ i : Fin n, b w i) = total w n := Fin.sum_univ_eq_sum_range (b w) n
  have hd : (lattice w n p : ℝ) = ∑ i : Fin n, ((p i).val : ℝ) * b w i := by
    simp [lattice,b]
  have hz : (∑ i : Fin n, ((p i).val - ((n:ℝ)-1)/2)) = 0 := by
    rw [sum_sub_distrib, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [linear, Function.comp_apply, grid, coeff, div_mul_div_comm, ← sum_div,
    argument, scale, hd, mul_comm (T w n) (n:ℝ)]
  congr 1
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hb, mul_comm (b w _)]
  ring

#print axioms rowEquiv
#print axioms probZ_shuffle
#print axioms lattice_linear
end A403329Cofinite