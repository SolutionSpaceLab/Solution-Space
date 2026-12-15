import A403329CofiniteCentralPerm

/-! Primitive implies uniform separation of two phases in the outer band.
The distance statement uses all integer lifts, so no choice of representatives enters it. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {R n : ℕ}

def B (w : Weight) (n : ℕ) := b w (n-1)

theorem b_unit (hw : StrictMono w) {i : ℕ} (hi : 0 < i) : 1 ≤ b w i := by
  have := hw hi
  unfold b
  exact_mod_cast (show 1 ≤ base w i by unfold base; omega)

theorem B_unit (hw : StrictMono w) (hn : 2 ≤ n) : 1 ≤ B w n :=
  b_unit hw (by omega)

def Separated (w : Weight) (n : ℕ) (η : ℝ) : Prop :=
  ∀ u : ℝ, |u| ≤ 1/2 → 1/2 ≤ |u| * B w n → ∀ ξ : ℝ,
    ∃ i < n, ∀ k : ℤ, η ≤ |u*b w i-ξ-k|

theorem fundamental (x : ℝ) (hx : |x| ≤ 1/2) (z : ℤ) :
    |x| ≤ |x-z| := by
  by_cases h : z = 0
  · simp [h]
  have hz : 1 ≤ |(z:ℝ)| := by exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr h; omega)
  have ht := abs_sub_abs_le_abs_sub (z:ℝ) x
  rw [abs_sub_comm (z:ℝ)] at ht
  linarith

def bezoutSize (j : ℕ) (c : ℕ → ℤ) := 1 + ∑ i ∈ range j, |(c (i+1):ℝ)|

private theorem bezout_control {j : ℕ} {c : ℕ → ℤ} (hc : Bezout w j c)
    {u d : ℝ} (hu : |u| ≤ 1/2) (hd : 0 < d) (k : ℕ → ℤ)
    (hk : ∀ i, i ≤ j → |u*b w i-k i| ≤ d) : |u| ≤ bezoutSize j c * d := by
  let z := ∑ i ∈ range j, c (i+1)*k (i+1)
  have he : (∑ i ∈ range j, (c (i+1):ℝ) * (u*b w (i+1)-k (i+1))) = u-z := by
    have h1 : ∑ i ∈ range j, (c (i+1):ℝ)*b w (i+1) = 1 := by
      unfold b
      exact_mod_cast (show ∑ i ∈ range j, c (i+1)*base w (i+1) = 1 from hc)
    simp only [mul_sub, sum_sub_distrib, mul_left_comm _ u, ← mul_sum, h1,mul_one,
      z,Int.cast_sum,Int.cast_mul]
  apply (fundamental u hu z).trans
  rw [← he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range j, |(c (i+1):ℝ)| * d := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk _ (mem_range.mp hi)) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul, bezoutSize,add_mul]; linarith

private theorem propagate (hw : StrictMono w) (hr : Ratio w R) {u d : ℝ}
    (hrd : (R:ℝ)*d ≤ 1/2) (h₁ : |u| * b w 1 ≤ 1/2) (k : ℕ → ℤ)
    (hk : ∀ i < n, |u*b w i-k i| ≤ d) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    |u| * b w i ≤ d := by
  have step' (j : ℕ) (hj : j < n) (h : |u| * b w j ≤ 1/2) : |u| * b w j ≤ d := by
    rw [← abs_of_nonneg (b_nonneg hw j), ← abs_mul] at h ⊢
    exact (fundamental _ h (k j)).trans (hk j hj)
  induction i,hi using Nat.le_induction with
  | base => exact step' _ hin h₁
  | succ i hi ih =>
    apply step' _ hin
    calc
      _ ≤ |u| * ((R:ℝ)*b w i) :=
        mul_le_mul_of_nonneg_left (b_bound hr hi) (abs_nonneg _)
      _ = (R:ℝ)*(|u| * b w i) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans hrd

theorem primitive_separation (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w) :
    ∃ η : ℝ, 0 < η ∧ ∃ N ≥ 2, ∀ n ≥ N, Separated w n η := by
  obtain ⟨j,hj,c,hc⟩ := (primitive_iff hw).mp hp
  let A := bezoutSize j c
  have ha : 0 < A := by unfold A bezoutSize; positivity
  have hb : 0 < b w 1 := lt_of_lt_of_le (by norm_num) (b_unit hw (by decide))
  have hR : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by have := hr.1; omega)
  let d := min (1/4) (min (1/(2*R:ℝ)) (1/(2*A*b w 1)))
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d ≤ 1/(2*R:ℝ) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : d ≤ 1/(2*A*b w 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₁ h₂
  refine ⟨d/2,half_pos hd,j+2,by omega,fun n hn u hu hB ξ => ?_⟩
  by_contra! he
  have hex : ∀ i : ℕ, ∃ z : ℤ, i < n → |u*b w i-ξ-z| < d/2 := by
    intro i
    by_cases hi : i < n
    · obtain ⟨z,hz⟩ := he i hi
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hi' => (hi hi').elim⟩
  choose z hz using hex
  let k := fun i => z i-z 0
  have hk : ∀ i < n, |u*b w i-k i| ≤ d := by
    intro i hi
    have h := abs_sub_le (u*b w i-ξ-z i) 0 (u*b w 0-ξ-z 0)
    rw [sub_zero,zero_sub,abs_neg] at h
    have eq : u*b w i-k i = (u*b w i-ξ-z i)-(u*b w 0-ξ-z 0) := by
      simp only [k,Int.cast_sub,b_zero]
      ring
    rw [eq]
    linarith only [h,hz i hi,hz 0 (by omega)]
  have hsmall : |u| ≤ A*d := bezout_control hc hu hd k (fun i hi => hk _ (by omega))
  have hstart : |u| * b w 1 ≤ 1/2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hsmall hb.le]
  have hlast : |u| * B w n ≤ d := propagate hw hr (by linarith only [h₁]) hstart k hk
    (by omega : 1 ≤ n-1) (by omega)
  have h₃ : d ≤ 1/4 := min_le_left _ _
  linarith only [hlast,hB,h₃]

#print axioms primitive_separation
end A403329Cofinite