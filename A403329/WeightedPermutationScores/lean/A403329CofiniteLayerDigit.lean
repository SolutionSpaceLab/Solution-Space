import A403329CofiniteLayerSample

/-! Real bins and circular bins. The center can be arbitrary, including
outside the unit interval. -/
noncomputable section
namespace A403329Cofinite
variable {D : ℕ} {x y a c δ : ℝ}

theorem same_bin (hx : 0 ≤ x) (hy : 0 ≤ y) (he : ⌊x⌋₊ = ⌊y⌋₊) : |x-y| ≤ 1 := by
  have h₁ := Nat.floor_le hx
  have h₂ := Nat.lt_floor_add_one x
  rw [he] at h₁ h₂
  exact abs_sub_le_iff.mpr (by
    constructor <;> linarith only [h₁,h₂,Nat.floor_le hy,Nat.lt_floor_add_one y])

def arcDigit (hD : 0 < D) (x : ℝ) : Fin D :=
  ⟨⌊(D:ℝ)*Int.fract x⌋₊, (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg x))).mpr
    (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one x))⟩

theorem arcDigit_close (hD : 0 < D) (he : arcDigit hD x = arcDigit hD y) :
    arcDist (x-y) ≤ 1/(D:ℝ) := by
  have h := same_bin (mul_nonneg (Nat.cast_nonneg D) (Int.fract_nonneg x))
    (mul_nonneg (Nat.cast_nonneg D) (Int.fract_nonneg y)) (congrArg Fin.val he)
  rw [← mul_sub, abs_mul, Nat.abs_cast, mul_comm, ← le_div_iff₀ (by positivity : (0:ℝ) < D)] at h
  refine (round_le (x-y) (⌊x⌋-⌊y⌋)).trans ?_
  rw [Int.cast_sub, show x-y-((⌊x⌋:ℝ)-⌊y⌋) = Int.fract x-Int.fract y by
    rw [← Int.self_sub_floor, ← Int.self_sub_floor]; ring]
  exact h

/-- Compare phases using two nearby representatives with a common digit. -/
theorem arcDigit_near (hD : 0 < D) (he : arcDigit hD a = arcDigit hD c)
    (hx : arcDist (x-a) ≤ δ) (hy : arcDist (y-c) ≤ δ) :
    arcDist (x-y) ≤ 2*δ + 1/(D:ℝ) := by
  have h := arcDigit_close hD he
  have hc : arcDist (c-y) ≤ δ := by
    apply (round_le (c-y) (-round (y-c))).trans
    rw [Int.cast_neg, show c-y- -(round (y-c):ℝ) = -(y-c-round (y-c)) by ring, abs_neg]
    exact hy
  linarith only [arc_triangle x a y, arc_triangle a c y, hx, h, hc]

#print axioms same_bin
#print axioms arcDigit_close
#print axioms arcDigit_near
end A403329Cofinite
