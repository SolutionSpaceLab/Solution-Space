import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Hankel determinants of the alternating binomial sums (OEIS A331474)

Paul Barry's conjecture, 17 January 2020. Source definitions and proposed series:
https://oeis.org/history/view?seq=A331473&v=16
https://oeis.org/history/view?seq=A331474&v=9

Lean 4.19.0, Mathlib v4.19.0. Run with
    lake env lean -DwarningAsError=true A331474.lean

OpenAI Codex developed this proof and its formalization. The determinant is taken
over the rationals, starting with the 1 by 1 matrix at index zero.
-/

noncomputable section
namespace A331474

section
open Polynomial

/-- A331473, the defining alternating binomial sum. -/
def moment (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℚ)^(m - k) * (Nat.choose (2*k + 2) k : ℚ)

/-- A331474, with both indices running from zero to n inclusive. -/
def hankel (n : ℕ) : ℚ :=
  (Matrix.of fun i j : Fin (n + 1) => moment (i.val + j.val)).det

theorem moment_step (m : ℕ) :
    moment (m + 1) + moment m = Nat.choose (2*m + 4) (m + 1) := by
  unfold moment
  rw [Finset.sum_range_succ]
  have h : (∑ k ∈ Finset.range (m + 1),
      (-1 : ℚ)^(m + 1 - k) * (Nat.choose (2*k + 2) k : ℚ)) =
      -(∑ k ∈ Finset.range (m + 1), (-1 : ℚ)^(m - k) * (Nat.choose (2*k + 2) k : ℚ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    rw [show m + 1 - k = m - k + 1 by omega, pow_succ]
    ring
  rw [h, Nat.sub_self, pow_zero, one_mul, show 2*(m+1)+2 = 2*m+4 by omega]
  ring

abbrev Functional := ℚ[X] →ₗ[ℚ] ℚ

def moments (s : ℕ → ℚ) : Functional :=
  Polynomial.lsum fun i => s i • LinearMap.id

theorem moments_pow (s : ℕ → ℚ) (m : ℕ) : moments s (X^m) = s m := by
  rw [moments, lsum_apply, X_pow_eq_monomial, sum_monomial_index _ _ (by simp)]
  simp

def B := moments moment

/-- Auxiliary binomial moments, used to construct the orthogonal basis. -/
def L := moments fun m => (Nat.choose (2*m+1) (m+1) : ℚ)

def P : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X - C 3
  | j + 2 => (X - C 2) * P (j + 1) - P j

theorem P_props (i : ℕ) : (P i).natDegree = i ∧ (P i).Monic := by
  induction i using Nat.twoStepInduction with
  | zero => exact ⟨natDegree_one, monic_one⟩
  | one => exact ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
  | more i h g =>
    have hm := (monic_X_sub_C 2).mul g.2
    have hd : ((X - C 2) * P (i+1)).natDegree = i + 2 := by
      rw [natDegree_mul (monic_X_sub_C _).ne_zero g.2.ne_zero, natDegree_X_sub_C, g.1]
      omega
    have lt : (P i).natDegree < ((X - C 2) * P (i+1)).natDegree := by omega
    rw [P]
    exact ⟨(natDegree_sub_eq_left_of_natDegree_lt lt).trans hd, hm.sub_of_left (degree_lt_degree lt)⟩

theorem L_const_mul (F : Functional) (a : ℚ) (f : ℚ[X]) :
    F (C a * f) = a * F f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Two applications of Pascal's rule. -/
private theorem pascal_two (m k : ℕ) :
    (Nat.choose (m + 2) (k + 2) : ℚ) =
    Nat.choose m k + 2 * (Nat.choose m (k + 1) : ℚ) + Nat.choose m (k + 2) := by
  rw [Nat.choose_succ_succ', Nat.choose_succ_succ', Nat.choose_succ_succ' m (k+1)]
  push_cast
  ring

/-- The moment of each basis polynomial against a monomial. -/
theorem mixed_moment (m i : ℕ) :
    L (P i * X^m) = Nat.choose (2*m+1) (m+i+1) := by
  induction i using Nat.twoStepInduction generalizing m with
  | zero =>
    rw [P, one_mul, L, moments_pow, Nat.add_zero]
  | one =>
    rw [P, sub_mul, map_sub, L_const_mul, ← pow_succ', L, moments_pow, moments_pow]
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, pascal_two (2*m+1) m]
    rw [← Nat.choose_symm_half m]
    ring
  | more i h g =>
    rw [P, sub_mul, sub_mul, sub_mul, mul_assoc, mul_assoc, map_sub, map_sub, L_const_mul,
      mul_left_comm X, ← pow_succ', g, g, h]
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, show m+1+(i+1)+1 = m+i+1+2 by omega,
      pascal_two, show m+(i+2)+1 = m+i+1+2 by omega, show m+(i+1)+1 = m+i+1+1 by omega]
    ring

/-! ## Orthogonality and the transformed moment functional -/

theorem apply_expansion (F : Functional) (f : ℚ[X]) (d : ℕ) (h : f.natDegree < d) :
    F f = ∑ i : Fin d, F (X^i.val) * f.coeff i.val := by
  conv_lhs => rw [as_sum_range' f d h]
  rw [map_sum, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_X_eq_monomial, map_smul, smul_eq_mul, mul_comm]

def against (f : ℚ[X]) : Functional := L.comp (LinearMap.mulLeft ℚ f)

theorem against_apply (f g : ℚ[X]) : against f g = L (f*g) := rfl

private theorem upper_ortho (i j : ℕ) (h : j ≤ i) :
    L (P i * P j) = if i = j then 1 else 0 := by
  have dj := (P_props j).1
  rw [← against_apply, apply_expansion _ _ (j+1) (by omega)]
  simp only [against_apply, mixed_moment]
  split
  · next eq =>
    subst i
    rw [Finset.sum_eq_single (Fin.last j)]
    · have mc := (P_props j).2
      rw [Fin.val_last, show j+j+1 = 2*j+1 by omega, Nat.choose_self, Nat.cast_one, one_mul]
      simpa only [dj] using (show (P j).coeff (P j).natDegree = 1 from mc)
    · intro k _ hk
      have ne : k.val ≠ j := by intro e; exact hk (Fin.ext e)
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · simp
  · next ne =>
    apply Finset.sum_eq_zero
    intro k _
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

theorem orthogonal (i j : ℕ) : L (P i * P j) = if i = j then 1 else 0 := by
  rcases le_total j i with h | h
  · exact upper_ortho i j h
  · rw [mul_comm, upper_ortho j i h]
    split_ifs <;> first | rfl | omega

def q : ℚ[X] := X * (X - C 2)

theorem moment_transform (f : ℚ[X]) : L (q * f) = B ((X+1) * f) := by
  have step (m : ℕ) : L (q * X^m) = B ((X+1) * X^m) := by
    rw [show q * X^m = P 1 * X^(m+1) + P 0 * X^(m+1) by
      rw [q, P, P, pow_succ, map_ofNat, map_ofNat]; ring]
    rw [map_add, mixed_moment, mixed_moment, add_mul, one_mul, ← pow_succ',
      map_add, B, moments_pow, moments_pow, moment_step, add_comm, ← Nat.cast_add,
      show m+1+0+1 = m+2 by omega, show m+1+1+1 = m+2+1 by omega,
      ← Nat.choose_succ_succ', show 2*(m+1)+1+1 = 2*m+4 by omega,
      Nat.choose_symm_of_eq_add (n := 2*m+4) (a := m+2+1) (b := m+1) (by omega)]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, mul_add, map_add, map_add, hf, hg]
  | monomial n a =>
    rw [← smul_X_eq_monomial, mul_smul_comm, mul_smul_comm, map_smul, map_smul, step]

/-- The extra row lets us compare the two moment functionals without division. -/
def U : Functional := B - against (X - C 3)
theorem U_apply (f : ℚ[X]) : U f = B f - L ((X - C 3)*f) := rfl

theorem U_mul_add (f : ℚ[X]) : U ((X+1) * f) = 3 * L f := by
  rw [U_apply, ← moment_transform, ← map_sub,
      show q*f - (X - C 3)*((X+1)*f) = C 3*f by
        rw [q, map_ofNat, map_ofNat]; ring, L_const_mul]

theorem U_mul_q (f : ℚ[X]) : U (q * f) = 3 * B f := by
  have eq : q*f = (X+1)*((X-C 3)*f) + C 3*f := by
    rw [q, map_ofNat, map_ofNat]; ring
  rw [eq, map_add, U_mul_add, L_const_mul, U_apply]
  ring

/-! ## Unitriangular changes of basis -/

def matrixOf (d : ℕ) (F : ℕ → Functional) (p : ℕ → ℚ[X]) :
    Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => F i.val (p j.val)

theorem basis_change (d : ℕ) (F : ℕ → Functional) (p : ℕ → ℚ[X])
    (h : ∀ j, (p j).natDegree = j ∧ (p j).Monic) :
    (matrixOf d F p).det = (matrixOf d F (fun i => X^i)).det := by
  let V := Matrix.of fun i j : Fin d => (p j.val).coeff i.val
  have hv : V.det = 1 := Matrix.det_matrixOfPolynomials (fun j : Fin d => p j.val)
    (fun j => (h j.val).1) (fun j => (h j.val).2)
  have eq : matrixOf d F p = matrixOf d F (fun i => X^i) * V := by
    ext i j
    rw [Matrix.mul_apply]
    exact apply_expansion (F i.val) (p j.val) d ((h j.val).1.trans_lt j.isLt)
  rw [eq, Matrix.det_mul, hv, mul_one]

/-- Two evaluation rows, one correction row, and the orthogonality rows. -/
def row : ℕ → Functional
  | 0 => leval 0
  | 1 => leval 2
  | 2 => U
  | i+3 => against (P i)

def cols : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | j+2 => q * X^j

def rows : ℕ → ℚ[X]
  | 0 => 1
  | i+1 => (X+1) * P i

theorem cols_props (j : ℕ) : (cols j).natDegree = j ∧ (cols j).Monic := by
  match j with
  | 0 => exact ⟨natDegree_one, monic_one⟩
  | 1 => exact ⟨natDegree_X, monic_X⟩
  | j+2 =>
    have hq : q.Monic := monic_X.mul (monic_X_sub_C _)
    refine ⟨?_, hq.mul (monic_X_pow j)⟩
    rw [cols, natDegree_mul hq.ne_zero (monic_X_pow _).ne_zero, q,
        natDegree_mul (monic_X).ne_zero (monic_X_sub_C _).ne_zero, natDegree_X,
        natDegree_X_sub_C, natDegree_X_pow]
    omega

theorem rows_props (i : ℕ) : (rows i).natDegree = i ∧ (rows i).Monic := by
  match i with
  | 0 => exact ⟨natDegree_one, monic_one⟩
  | i+1 =>
    have hm : (X + 1 : ℚ[X]).Monic := by simpa using (monic_X_add_C (1 : ℚ))
    have hd : (X + 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1 : ℚ)
    refine ⟨?_, hm.mul (P_props i).2⟩
    rw [rows, natDegree_mul hm.ne_zero (P_props i).2.ne_zero, hd, (P_props i).1, add_comm]

theorem peel {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (hz : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hz]

def momentsAt (j : ℕ) : Functional := B.comp (LinearMap.mulLeft ℚ (X^j))

theorem transformed_rows (n : ℕ) : (matrixOf (n+1) momentsAt rows).det = hankel n := by
  rw [basis_change _ _ _ rows_props]
  unfold hankel
  congr 1
  ext i j
  change B (X^i.val * X^j.val) = moment (i.val+j.val)
  rw [← pow_add, B, moments_pow]

def weight (i : ℕ) : ℚ := if i = 0 then 3 else 1

theorem lower_entry (i j : ℕ) :
    row (i+2) (cols (j+2)) = weight i * momentsAt j (rows i) := by
  cases i with
  | zero =>
    change U (q * X^j) = 3 * B (X^j * 1)
    rw [U_mul_q, mul_one]
  | succ i =>
    change L (P i * (q * X^j)) = 1 * B (X^j * ((X+1) * P i))
    rw [one_mul, mul_left_comm (P i), moment_transform]
    congr 1
    ring

/-- The evaluation rows contribute 1 and 2. The remaining block contributes 3 H_n. -/
theorem first_basis (n : ℕ) : (matrixOf (n+3) row cols).det = 6 * hankel n := by
  let A := matrixOf (n+3) row cols
  let J := A.submatrix Fin.succ Fin.succ
  have h0 (j : Fin (n+2)) : A 0 j.succ = 0 := by
    change eval 0 (cols (j.val+1)) = 0
    cases j.val with
    | zero => simp [cols]
    | succ j => simp [cols, q]
  have h1 (j : Fin (n+1)) : J 0 j.succ = 0 := by
    change eval 2 (q * X^j.val) = 0
    simp [q]
  have ha : A 0 0 = 1 := by change eval 0 (1 : ℚ[X]) = 1; simp
  have hj : J 0 0 = 2 := by change eval 2 (X : ℚ[X]) = 2; simp
  let v : Fin (n+1) → ℚ := fun i => weight i.val
  have hv : ∏ i, v i = 3 := by rw [Fin.prod_univ_succ]; simp [v, weight]
  have block : J.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j => v i * (matrixOf (n+1) momentsAt rows).transpose i j := by
    ext i j
    exact lower_entry i.val j.val
  change A.det = _
  rw [peel A h0, ha, one_mul]
  change J.det = _
  rw [peel J h1, hj, block, Matrix.det_mul_column, hv, Matrix.det_transpose,
    transformed_rows]
  ring

/-! ## Reduction to the last three columns -/

def tail3 {n : ℕ} (A : Matrix (Fin (n+3)) (Fin (n+3)) ℚ) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => A ⟨i.val, by omega⟩ ⟨n+j.val, by omega⟩

/-- Expand along the first remaining orthogonality row, always at position 3. -/
theorem strip (n : ℕ) (A : Matrix (Fin (n+3)) (Fin (n+3)) ℚ)
    (h : ∀ i j, 3 ≤ i.val → A i j = if i.val = j.val + 3 then 1 else 0) :
    A.det = (-1 : ℚ)^n * (tail3 A).det := by
  induction n with
  | zero =>
    have eq : tail3 A = A := by
      ext i j
      simp [tail3]
    rw [eq, pow_zero, one_mul]
  | succ n ih =>
    let p : Fin (n+1+3) := ⟨3, by omega⟩
    let M := A.submatrix p.succAbove Fin.succ
    have hm (i j : Fin (n+3)) (hi : 3 ≤ i.val) :
        M i j = if i.val = j.val + 3 then 1 else 0 := by
      have hp : p ≤ i.castSucc := hi
      rw [show M i j = A (p.succAbove i) j.succ from rfl,
        Fin.succAbove_of_le_castSucc p i hp, h _ _ (by simp; omega)]
      simp only [Fin.val_succ]
      split_ifs <;> first | rfl | omega
    have eq : tail3 M = tail3 A := by
      ext i j
      simp only [tail3, Matrix.of_apply, M, Matrix.submatrix_apply]
      rw [Fin.succAbove_of_castSucc_lt p ⟨i.val, by omega⟩ (by exact i.isLt)]
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    rw [Matrix.det_succ_row A p, Finset.sum_eq_single 0]
    · rw [h p 0 (by exact le_rfl), if_pos (by rfl),
        show (0 : Fin (n+1+3)).succAbove = Fin.succ from funext Fin.zero_succAbove]
      change (-1 : ℚ)^(3+0) * 1 * M.det = _
      rw [ih M hm, eq, pow_succ (-1 : ℚ) n]
      ring
    · intro j _ hj
      have hv : j.val ≠ 0 := by intro e; exact hj (Fin.ext e)
      rw [h p j (by exact le_rfl), if_neg (show (3 : ℕ) ≠ j.val + 3 by omega),
        mul_zero, zero_mul]
    · simp

def r (i : ℕ) := (P i).eval 0
def s (i : ℕ) := (P i).eval 2
def u (i : ℕ) := U (P i)

/-- Using the orthogonal polynomials as columns leaves a 3 by 3 determinant. -/
theorem reduction (n : ℕ) :
    6 * hankel n = (-1 : ℚ)^n * (
      r n * s (n+1) * u (n+2) - r n * s (n+2) * u (n+1)
      - r (n+1) * s n * u (n+2) + r (n+1) * s (n+2) * u n
      + r (n+2) * s n * u (n+1) - r (n+2) * s (n+1) * u n) := by
  rw [← first_basis, basis_change _ _ _ cols_props, ← basis_change _ _ _ P_props,
    strip, Matrix.det_fin_three]
  · rfl
  · intro i j hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    change row i.val (P j.val) = _
    rw [hk, Nat.add_comm 3 k]
    change L (P k * P j.val) = _
    simp only [orthogonal, Nat.add_right_cancel_iff]

/-! ## Values of the three remaining rows -/

theorem r_formula (j : ℕ) : r j = (-1 : ℚ)^j * (2*(j : ℚ)+1) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [r, P]
  | one => norm_num [r, P]
  | more i h g =>
    have step : r (i+2) = -2*r (i+1) - r i := by
      unfold r
      rw [P, eval_sub, eval_mul, eval_sub, eval_X, eval_C, zero_sub]
    rw [step, g, h, pow_add, pow_add]
    push_cast
    ring

theorem s_step (i : ℕ) : s (i+2) = -s i := by
  unfold s
  rw [P, eval_sub, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, zero_sub]

theorem u_zero : u 0 = 1 := by
  have h : B 1 = 1 := by
    rw [B, ← pow_zero (X : ℚ[X]), moments_pow]
    simp [moment]
  have hP : P 0 = 1 := rfl
  change U (P 0) = 1
  rw [U_apply, hP, h, show X - C (3 : ℚ) = P 1 from rfl,
    ← hP, orthogonal]
  norm_num

theorem u_one : u 1 = -1 := by
  have h : L (P 0) = 1 := by simpa only [P, mul_one, if_true] using orthogonal 0 0
  have eq : P 1 = (X+1) * P 0 - C 4 * P 0 := by
    rw [P, P, map_ofNat, map_ofNat]
    ring
  unfold u
  rw [eq, map_sub, U_mul_add, L_const_mul, h, show U (P 0) = 1 from u_zero]
  norm_num

theorem u_step (i : ℕ) : u (i+2) = -3*u (i+1) - u i := by
  have h : L (P (i+1)) = 0 := by
    simpa only [show P 0 = 1 from rfl, one_mul, if_neg (Nat.zero_ne_add_one i)]
      using orthogonal 0 (i+1)
  have eq : X - C (2 : ℚ) = (X+1) - C 3 := by rw [map_ofNat, map_ofNat]; ring
  unfold u
  rw [P, eq, sub_mul, map_sub, map_sub, U_mul_add, h, L_const_mul]
  ring

theorem cancel_sign (m : ℕ) : (-1 : ℚ)^m * (-1 : ℚ)^m = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- G m is F_(4m). -/
def G (m : ℕ) : ℚ := Nat.fib (4*m)

theorem G_step (m : ℕ) : G (m+2) = 7*G (m+1) - G m := by
  unfold G
  rw [show 4*(m+2) = 4*m+8 by omega, show 4*(m+1) = 4*m+4 by omega]
  rw [@Nat.fib_add_two (4*m+6), @Nat.fib_add_two (4*m+5), @Nat.fib_add_two (4*m+4),
    @Nat.fib_add_two (4*m+3), @Nat.fib_add_two (4*m+2), @Nat.fib_add_two (4*m+1),
    @Nat.fib_add_two (4*m)]
  push_cast
  ring

theorem s_pair (m : ℕ) : s (2*m) = (-1 : ℚ)^m ∧ s (2*m+1) = -(-1 : ℚ)^m := by
  induction m with
  | zero => norm_num [s, P]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, s_step, s_step (2*m+1), ih.1, ih.2, pow_succ]
    simp

theorem u_pair (m : ℕ) :
    u (2*m) = (G (m+1) - 5*G m)/3 ∧
    u (2*m+1) = (2*G m - G (m+1))/3 := by
  induction m with
  | zero => norm_num [G, Nat.fib_add_two, u_zero, u_one]
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, u_step (2*m+1), u_step (2*m),
      ih.1, ih.2, G_step m]
    constructor <;> ring

end

/-! ## Fibonacci formulas and signs -/

/-- Substitute the row recurrences into the six terms and cancel the two signs. -/
theorem two_rows (n : ℕ) :
    6 * hankel n =
      -(6*(n : ℚ)+3) * s (n+1) * u (n+1) - (4*n+6) * s (n+1) * u n
      - (2*n+3) * s n * u (n+1) := by
  rw [reduction, r_formula, r_formula, r_formula, s_step, u_step, pow_add, pow_add]
  push_cast
  conv_rhs => rw [← one_mul (_ - _), ← cancel_sign n]
  ring

theorem fibonacci_even (m : ℕ) :
    3 * hankel (2*m) = (-1 : ℚ)^m * (G (m+1) - (4*(m : ℚ)+5)*G m) := by
  have h := two_rows (2*m)
  rw [(s_pair m).1, (s_pair m).2, (u_pair m).1, (u_pair m).2] at h
  push_cast at h
  linear_combination h / 2

theorem fibonacci_odd (m : ℕ) :
    3 * hankel (2*m+1) = (-1 : ℚ)^m * ((4*(m : ℚ)+3)*G (m+1) + G m) := by
  have h := two_rows (2*m+1)
  rw [s_step (2*m), u_step (2*m), (s_pair m).1, (s_pair m).2,
    (u_pair m).1, (u_pair m).2] at h
  push_cast at h
  linear_combination h / 2

theorem G_positive (m : ℕ) : 0 < G (m+1) := by
  unfold G
  exact_mod_cast Nat.fib_pos.mpr (show 0 < 4*(m+1) by omega)

theorem signs (m : ℕ) :
    0 < (-1 : ℚ)^m * hankel (2*m+1) ∧ 0 < (-1 : ℚ)^m * hankel (2*m+2) := by
  have hp := G_positive m
  have hn : 0 ≤ G m := Nat.cast_nonneg _
  have hm : 0 ≤ (m : ℚ) * G (m+1) := mul_nonneg (Nat.cast_nonneg m) hp.le
  constructor
  · have h := congrArg (fun x => (-1 : ℚ)^m * x) (fibonacci_odd m)
    dsimp only at h
    rw [← mul_assoc ((-1 : ℚ)^m) ((-1 : ℚ)^m), cancel_sign] at h
    linarith
  · have h := congrArg (fun x => (-1 : ℚ)^m * x) (fibonacci_even (m+1))
    dsimp only at h
    rw [show 2*(m+1) = 2*m+2 by omega, pow_succ, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, cancel_sign, G_step m] at h
    push_cast at h
    linarith

theorem hankel_zero : hankel 0 = 1 := by
  have h := fibonacci_even 0
  norm_num [G, Nat.fib_add_two] at h
  linarith

theorem hankel_ne_zero (n : ℕ) : hankel n ≠ 0 := by
  rcases n with _ | n
  · rw [hankel_zero]; exact one_ne_zero
  rcases show n+1 = 2*(n/2)+1 ∨ n+1 = 2*(n/2)+2 by omega with h | h
  · rw [h]; exact right_ne_zero_of_mul ((signs (n/2)).1.ne')
  · rw [h]; exact right_ne_zero_of_mul ((signs (n/2)).2.ne')

/-! ## The recurrence and its initial conditions -/

private theorem scale_recurrence (a b c d e : ℚ) :
    a + 14*b + 51*c + 14*d + e = 0 ↔
    3*a + 14*(3*b) + 51*(3*c) + 14*(3*d) + 3*e = 0 := by
  constructor <;> intro h <;> linarith

theorem recurrence (n : ℕ) :
    hankel (n+8) + 14*hankel (n+6) + 51*hankel (n+4) + 14*hankel (n+2) + hankel n = 0 := by
  rw [scale_recurrence]
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2, by omega⟩
  · rw [show 2*m+8 = 2*(m+4) by omega, show 2*m+6 = 2*(m+3) by omega,
      show 2*m+4 = 2*(m+2) by omega, show 2*m+2 = 2*(m+1) by omega]
    simp only [fibonacci_even]
    rw [G_step (m+3), G_step (m+2), G_step (m+1), G_step m]
    simp only [pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  · rw [show 2*m+1+8 = 2*(m+4)+1 by omega, show 2*m+1+6 = 2*(m+3)+1 by omega,
      show 2*m+1+4 = 2*(m+2)+1 by omega, show 2*m+1+2 = 2*(m+1)+1 by omega]
    simp only [fibonacci_odd]
    rw [G_step (m+3), G_step (m+2), G_step (m+1), G_step m]
    simp only [pow_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring

theorem initial_values :
    hankel 0 = 1 ∧ hankel 1 = 3 ∧ hankel 2 = 2 ∧ hankel 3 = -50 ∧
    hankel 4 = -43 ∧ hankel 5 = 535 ∧ hankel 6 = 487 ∧ hankel 7 = -4983 := by
  have h0 := fibonacci_odd 0
  have h1 := fibonacci_even 1
  have h2 := fibonacci_odd 1
  have h3 := fibonacci_even 2
  have h4 := fibonacci_odd 2
  have h5 := fibonacci_even 3
  have h6 := fibonacci_odd 3
  norm_num [G, Nat.fib_add_two] at h0 h1 h2 h3 h4 h5 h6
  exact ⟨hankel_zero, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

section

/-! ## The conjectured formal power series -/

open PowerSeries

private theorem coeff_product (F : PowerSeries ℚ) (n : ℕ) :
    coeff ℚ n (F * (1 + 7*X^2 + X^4)^2) =
      coeff ℚ n F + 14 * (if 2 ≤ n then coeff ℚ (n-2) F else 0)
      + 51 * (if 4 ≤ n then coeff ℚ (n-4) F else 0)
      + 14 * (if 6 ≤ n then coeff ℚ (n-6) F else 0)
      + (if 8 ≤ n then coeff ℚ (n-8) F else 0) := by
  rw [show F * (1 + 7*X^2 + X^4)^2 =
      F + C ℚ 14 * (F * X^2) + C ℚ 51 * (F * X^4) + C ℚ 14 * (F * X^6) + F * X^8 by
        simp only [map_ofNat]
        ring]
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow']

set_option maxHeartbeats 1200000 in
theorem cleared_series :
    PowerSeries.mk hankel * (1 + 7*X^2 + X^4)^2 =
      1 + 3*X + 16*X^2 - 8*X^3 + 36*X^4 - 12*X^5 + X^6 - X^7 := by
  rw [show (1 + 3*X + 16*X^2 - 8*X^3 + 36*X^4 - 12*X^5 + X^6 - X^7 : PowerSeries ℚ) =
      1 + C ℚ 3 * X^1 + C ℚ 16 * X^2 - C ℚ 8 * X^3 + C ℚ 36 * X^4 - C ℚ 12 * X^5
        + X^6 - X^7 by simp only [map_ofNat, pow_one]]
  apply PowerSeries.ext
  intro n
  simp only [coeff_product, coeff_mk, map_sub, map_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_one]
  by_cases h : n ≤ 7
  · obtain ⟨a, b, c, d, e, f, g, k⟩ := initial_values
    interval_cases n <;> norm_num [a, b, c, d, e, f, g, k]
  · simp (disch := omega) only [if_pos, if_neg, add_zero, sub_zero]
    rw [show n-2 = n-8+6 by omega, show n-4 = n-8+4 by omega, show n-6 = n-8+2 by omega]
    nth_rw 1 [show n = n-8+8 by omega]
    exact recurrence (n-8)

/-- Paul Barry's conjectured generating function for A331474. -/
theorem generating_function :
    PowerSeries.mk hankel =
      (1 + 3*X + 16*X^2 - 8*X^3 + 36*X^4 - 12*X^5 + X^6 - X^7) *
      ((1 + 7*X^2 + X^4)^2)⁻¹ := by
  exact (eq_mul_inv_iff_mul_eq (by simp)).mpr cleared_series

end

/-! ## Minimality, including recurrences valid only from some index onward -/

open Polynomial

def numerator : ℚ[X] :=
  1 + 3*X + 16*X^2 - 8*X^3 + 36*X^4 - 12*X^5 + X^6 - X^7

def quartic : ℚ[X] := 1 + 7*X^2 + X^4

/-- An explicit Bézout identity avoids any irreducibility assumption. -/
theorem reduced : IsCoprime numerator (quartic^2) := by
  let a : ℚ[X] := -41 - 281*X - 6*X^2 - 41*X^3
  let b : ℚ[X] := 221 + 404*X - 42*X^2 + 1399*X^3 - 480*X^4 + 35*X^5 - 41*X^6
  have bezout : a * numerator + b * quartic = C 180 := by
    unfold a b numerator quartic
    rw [map_ofNat]
    ring
  apply IsCoprime.pow_right
  refine ⟨C (1/180) * a, C (1/180) * b, ?_⟩
  rw [mul_assoc, mul_assoc (C _) b, ← mul_add, bezout, ← map_mul]
  norm_num

theorem denominator_degree : (quartic^2).natDegree = 8 := by
  have lt : (1 + 7 * X^2 : ℚ[X]).natDegree < (X^4 : ℚ[X]).natDegree := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [natDegree_one, natDegree_X_pow, max_lt_iff]
    exact ⟨by decide, lt_of_le_of_lt (natDegree_mul_le) (by
      rw [natDegree_ofNat, natDegree_X_pow]; decide)⟩
  rw [natDegree_pow, quartic, natDegree_add_eq_right_of_natDegree_lt lt, natDegree_X_pow]

theorem denominator_dvd (R S : ℚ[X])
    (h : PowerSeries.mk hankel * (R : PowerSeries ℚ) = (S : PowerSeries ℚ)) :
    quartic^2 ∣ R := by
  let ι : ℚ[X] →+* PowerSeries ℚ := coeToPowerSeries.ringHom
  have hι : ι X = PowerSeries.X := coe_X
  have eq : PowerSeries.mk hankel * ι (quartic^2) = ι numerator := by
    simp only [quartic, numerator, map_pow, map_add, map_one, map_sub, map_mul, map_ofNat, hι]
    exact cleared_series
  apply reduced.symm.dvd_of_dvd_mul_left
  refine ⟨S, coe_injective ℚ ?_⟩
  change ι (numerator * R) = ι (quartic^2 * S)
  change PowerSeries.mk hankel * ι R = ι S at h
  rw [map_mul, map_mul, ← eq, ← h]
  ring

/-- An eventual relation with rational coefficients c₀,...,c_d and a nonzero
coefficient of H_n must have lag at least eight. The starting point N is arbitrary. -/
theorem minimal_recurrence (d N : ℕ) (c : ℕ → ℚ) (hc : c 0 ≠ 0)
    (h : ∀ n ≥ N, ∑ i ∈ Finset.range (d+1), c i * hankel (n-i) = 0) :
    8 ≤ d := by
  let R : ℚ[X] := ∑ i ∈ Finset.range (d+1), C (c i) * X^i
  have nonzero : R ≠ 0 := by
    have h0 : R.coeff 0 = c 0 := by
      simp [R, finset_sum_coeff, coeff_C_mul_X_pow]
    intro hr
    rw [hr, coeff_zero] at h0
    exact hc h0.symm
  have bound : R.natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  let F := PowerSeries.mk hankel * (R : PowerSeries ℚ)
  have vanish (n : ℕ) (hn : N + d ≤ n) : PowerSeries.coeff ℚ n F = 0 := by
    rw [← h n (by omega)]
    change PowerSeries.coeff ℚ n
      (PowerSeries.mk hankel * coeToPowerSeries.ringHom R) = _
    unfold R
    rw [map_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [coeToPowerSeries.ringHom_apply, coe_mul, coe_C, coe_pow, coe_X,
      mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      if_pos (by omega), PowerSeries.coeff_mk]
  have finite : F = (PowerSeries.trunc (N+d) F : PowerSeries ℚ) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · exact vanish n (by omega)
  rw [← denominator_degree]
  exact (natDegree_le_of_dvd (denominator_dvd R _ finite) nonzero).trans bound

#print axioms moment_step
#print axioms mixed_moment
#print axioms orthogonal
#print axioms moment_transform
#print axioms first_basis
#print axioms reduction
#print axioms fibonacci_even
#print axioms fibonacci_odd
#print axioms signs
#print axioms hankel_ne_zero
#print axioms recurrence
#print axioms initial_values
#print axioms generating_function
#print axioms reduced
#print axioms denominator_dvd
#print axioms minimal_recurrence

end A331474
end
