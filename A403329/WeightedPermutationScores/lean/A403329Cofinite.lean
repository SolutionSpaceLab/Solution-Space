import A403329CofiniteAudit

/-! Entrypoint. Theorems C and D are unconditional. Section 2 uses
LocalLimit plus a central density estimate or the mixture input. -/
noncomputable section
namespace A403329Cofinite
open A403329 Finset
variable {w : Weight}

/-- Formula (1), in terms of the translated weights. -/
def BoundedRatios (w : Weight) := ∃ M : ℝ, ∀ i : ℕ, 1 ≤ i → b w (i+1)/b w i ≤ M

theorem bounded_iff (hw : StrictMono w) : BoundedRatios w ↔ ∃ R, Ratio w R := by
  have hb (i : ℕ) (hi : 1 ≤ i) : 0 < b w i := by
    simpa using b_strict hw (show 0 < i from hi)
  constructor
  · rintro ⟨M,hM⟩
    obtain ⟨R,hR⟩ := exists_nat_ge (max M 2)
    have h2 := (le_max_right M 2).trans hR
    refine ⟨R,by exact_mod_cast h2, fun i hi => ?_⟩
    have h := (div_le_iff₀ (hb i hi)).mp ((hM i hi).trans ((le_max_left M 2).trans hR))
    unfold b at h
    exact_mod_cast h
  rintro ⟨R,hR⟩
  exact ⟨R,fun i hi => (div_le_iff₀ (hb i hi)).mpr (b_bound hR hi)⟩

theorem mainA (hw : StrictMono w) (hb : BoundedRatios w)
    (analysis : ∀ R, Ratio w R → ∀ j, 0 < j → ∀ c, Bezout w j c →
      ∃ f, LocalLimit w f ∧ MixtureInput f) :
    (Cofinite w ↔ Primitive w) ∧ (Primitive w → Superpoly w) := by
  obtain ⟨R,hR⟩ := (bounded_iff hw).mp hb
  exact sufficient_from_mix hw hR (analysis R hR)

/-- Two new high positions: one extra witness whose first label is one. -/
theorem outside_pair {k : ℕ} {x : Row} (hx : IsPerm k x) (w : Weight) :
    ∃ y, IsPerm (k+2) y ∧ idx y 0 = 1 ∧
      score w (k+2) y = score w k x + step w (k+1) := by
  let y := 1 :: 0 :: x.map (2+·)
  have hy : IsPerm (k+2) y := by
    have h : y.Perm (pad 2 x) := List.Perm.swap _ _ _
    rw [Nat.add_comm k 2]
    exact h.trans (hx.pad 2)
  refine ⟨y,hy,rfl,?_⟩
  have he := embed w hx 2
  rw [Nat.add_comm 2 k] at he
  rw [← he,score,score, step]
  rw [sum_range_succ', sum_range_succ' (fun i => offset y (i+1) * w (k+2-1-(i+1))) k,
    sum_range_succ' (fun i => offset (pad 2 x) i * w (k+2-1-i)) (k+1),
    sum_range_succ' (fun i => offset (pad 2 x) (i+1) * w (k+2-1-(i+1))) k]
  have eq (i : ℕ) : offset y (i+1+1) = offset (pad 2 x) (i+1+1) := rfl
  simp only [eq]
  have hy0 : offset y 0 = 1 := rfl
  have hy1 : offset y (0+1) = -1 := rfl
  have hx0 : offset (pad 2 x) 0 = 0 := rfl
  have hx1 : offset (pad 2 x) (0+1) = 0 := rfl
  rw [hy0,hy1,hx0,hx1]
  simp only [show k+2-1 = k+1 by omega, Nat.add_sub_cancel, Nat.sub_zero]
  ring

theorem repeated {d h : ℤ} (hd : Present w d)
    (ht : ∀ N : ℕ, ∃ i ≥ N, step w i = h) : ¬ FiniteAt w (d+h) := by
  intro hf
  obtain ⟨N,hN⟩ := (finite_iff_constant _ _).mp hf
  obtain ⟨k,_,hk⟩ := hd
  obtain ⟨i,hi,he⟩ := ht (N+k+1)
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨x,hx,hs⟩ := Blocks.grow (show Blocks.AtLength w k d from hk)
      (show k ≤ i by omega)
    obtain ⟨y,hy,h0,hs'⟩ := outside_pair hx w
    rw [hs,he] at hs'
    have sub := pad_subset w (d+h) 1 (i+1)
    rw [show 1+(i+1) = i+2 by omega] at sub
    have ne : ¬ witnesses (i+2) (score w (i+2)) (d+h) ⊆
        (witnesses (i+1) (score w (i+1)) (d+h)).image (pad 1) := by
      intro hsub
      obtain ⟨z,_,hz⟩ := mem_image.mp (hsub (mem_wit.mpr ⟨hy,hs'⟩))
      have hh := idx_pad_lt z (by decide : 0 < 1)
      rw [hz,h0] at hh
      contradiction
    have hl := card_lt_card (show _ ⊂ _ from ⟨sub,ne⟩)
    rw [card_image_of_injective _ (pad_inj _)] at hl
    change mass w (i+1) (d+h) < mass w (i+2) (d+h) at hl
    rw [hN _ (by omega),hN (i+2) (by omega)] at hl
    exact lt_irrefl _ hl

theorem repeated_tail {F h : ℕ} (hc : ∀ d : ℕ, F ≤ d → Present w d)
    (ht : ∀ N : ℕ, ∃ i ≥ N, step w i = h) (d : ℕ) (hd : F+h ≤ d) :
    ¬ FiniteAt w d := by
  have h' := repeated (hc (d-h) (by omega)) ht
  rwa [show (↑(d-h) : ℤ)+h = d by omega] at h'

/-- The uniform k-window in §4.1. -/
theorem cutoff {a : ℝ} (ha : 1 < a) (hw : StrictMono w)
    (hl : ∀ i : ℕ, 1 ≤ i → a*b w i ≤ b w (i+1)) (d : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ (d:ℝ) < (1-1/a)*b w k ∧
      (∀ j, 2 ≤ j → j < k → (1-1/a)*b w j ≤ (d:ℝ)) ∧
      ∀ n ≥ k, ∀ u : ℕ, u ≤ d → mass w n u = mass w k u := by
  have ha' : 0 < a := by linarith
  have hκ : 0 < 1-1/a := sub_pos.mpr ((div_lt_iff₀ ha').mpr (by linarith))
  have hg (i : ℕ) : (i:ℝ) ≤ b w i := by
    have ih : (i:ℤ) ≤ base w i := by
      induction i with
      | zero => simp [base]
      | succ i ih => have := hw (show i < i+1 by omega); unfold base at *; omega
    unfold b
    exact_mod_cast ih
  have ex : ∃ i : ℕ, 2 ≤ i ∧ (d:ℝ) < (1-1/a)*b w i := by
    obtain ⟨i,hi⟩ := exists_nat_gt ((d:ℝ)/(1-1/a))
    rw [div_lt_iff₀ hκ] at hi
    refine ⟨i+2,by omega,hi.trans_le ?_⟩
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((hg i).trans ((b_strict hw).monotone (by omega))) hκ.le
  classical
  let k := Nat.find ex
  obtain ⟨hk,hk'⟩ := Nat.find_spec ex
  refine ⟨k,hk,hk',fun j hj hj' => le_of_not_gt fun h => Nat.find_min ex hj' ⟨hj,h⟩,?_⟩
  have tail : ∀ i ≥ k, (d:ℤ) < step w i := by
    intro i hi
    have he := hk'.trans_le (mul_le_mul_of_nonneg_left ((b_strict hw).monotone hi) hκ.le)
    have h := hl (i-1) (by change 2 ≤ k at hk; omega)
    rw [Nat.sub_add_cancel (by change 2 ≤ k at hk; omega : 1 ≤ i)] at h
    have low : (1-1/a)*b w i ≤ b w i - b w (i-1) := by
      have := (le_div_iff₀ ha').mpr (by rwa [mul_comm] : b w (i-1)*a ≤ b w i)
      rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
      linarith
    have eq : b w i - b w (i-1) = (step w i : ℝ) := by
      simp only [b,base,step,Int.cast_sub]; ring
    rw [eq] at low
    exact_mod_cast he.trans_le low
  exact fun n hn u hu => stable hw (by change 2 ≤ k at hk; omega) tail (by omega) hn

#print axioms mainA
#print axioms repeated_tail
#print axioms cutoff
end A403329Cofinite
