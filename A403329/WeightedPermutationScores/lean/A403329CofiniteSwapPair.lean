import A403329CofiniteSwapMatch

/-! Formula (11) on the circle and on the no-wrap band for the original phi. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

variable {w : Weight} {u : ℝ}

def angles (w : Weight) (n : ℕ) (u : ℝ) (i : Fin n) := u*b w i

theorem phi_of_damps (hw : StrictMono w) (hn : 2 ≤ n) {C : ℝ} (hc : 0 ≤ C)
    (hd : Damps (angles w n u) univ (C^2)) :
    |phi w n (u*scale w n)| ≤ C := by
  let c := -(u*(((n:ℝ)-1)/2 * total w n))
  let f : Shuffle n → ℂ := fun _ => turn c
  have hf : FreeOn univ f := fun _ _ _ _ _ => rfl
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he : energy f = (n.factorial:ℝ) := by simp [energy,f,Shuffle,Fintype.card_perm]
  have h := hd f hf
  rw [he,← sq,← mul_pow] at h
  have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hfac.le hc)).mp h
  have e (p : Shuffle n) :
      (f p * carrier (angles w n u) p).re =
        cos (2*π*(u * scale w n)*argument w n (lattice w n p)) := by
    have hL := scale_pos hw hn
    have hsum : ∑ i, angles w n u i * (p i).val = u*(lattice w n p:ℝ) := by
      simp [lattice,angles,b,mul_sum,mul_assoc,mul_comm,mul_left_comm]
    unfold f carrier
    rw [hsum,← turn_add,turn_re,argument]
    congr 1
    unfold c
    field_simp
    ring
  rw [phi,abs_div,abs_of_pos hfac,div_le_iff₀ hfac,mul_comm C]
  simp_rw [← e,← Complex.re_sum]
  exact (Complex.abs_re_le_norm _).trans hb

theorem phi_pair_circle (hw : StrictMono w) (hn : 64 ≤ n) (u : ℝ) :
    |phi w n (u*scale w n)| ≤
      exp (-(1/4096:ℝ)*(arcSum (angles w n u) univ/(2*n))) :=
  phi_of_damps hw (by omega) (exp_pos _).le (damp_univ hn _)

theorem arcSum_near (hw : StrictMono w) (hu : 0 ≤ u) (hb : u*B w n ≤ 1/2) :
    arcSum (angles w n u) univ = pairSum w n u := by
  have h (i : Fin n) : u*b w i ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨mul_nonneg hu (b_nonneg hw _),
      (mul_le_mul_of_nonneg_left ((b_strict hw).monotone
        (show i.val ≤ n-1 by omega)) hu).trans hb⟩
  have he (i j : Fin n) :
      edgeCost n (angles w n u i-angles w n u j) =
      min (((n:ℝ)*u*(b w i-b w j))^2) 1 := by
    have hx : |u*b w i-u*b w j| ≤ 1/2 :=
      abs_le.mpr ⟨by linarith [(h i).1,(h j).2],by linarith [(h j).1,(h i).2]⟩
    rw [edgeCost,angles,angles,arcDist_eq hx,mul_pow,sq_abs,← mul_pow,← mul_sub,← mul_assoc]
  unfold arcSum pairSum
  let g (i j : ℕ) := min (((n:ℝ)*u*(b w i-b w j))^2) 1
  simp_rw [he]
  change (∑ i : Fin n, ∑ j : Fin n, g i j) = ∑ i ∈ range n, ∑ j ∈ range n, g i j
  simp_rw [Fin.sum_univ_eq_sum_range (g _) n]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, g i j) n

theorem phi_pair_near (hw : StrictMono w) (hn : 64 ≤ n)
    (hu : 0 ≤ u) (hb : u*B w n ≤ 1/2) :
    |phi w n (u*scale w n)| ≤ exp (-(1/4096:ℝ)*(pairSum w n u/(2*n))) := by
  rw [← arcSum_near hw hu hb]
  exact phi_pair_circle hw hn _

#print axioms phi_of_damps
#print axioms phi_pair_circle
#print axioms arcSum_near
#print axioms phi_pair_near
end A403329Cofinite
