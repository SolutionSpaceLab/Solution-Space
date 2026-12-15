import A403329CofiniteLayerSample

/-! Propagation through one sample per p consecutive indices. On reaching
the last weight, the earlier half-turn cluster lemma recovers W/n. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {n m R p : ℕ} {u v ξ ζ W d : ℝ}

theorem weight_stride (hw : StrictMono w) (hr : Ratio w R) {i j : ℕ}
    (hi : 1 ≤ i) (hj : j ≤ i+p) : b w j ≤ (R:ℝ)^p * b w i := by
  apply ((b_strict hw).monotone hj).trans
  clear hj
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact (b_bound hr (by omega)).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem sampled_half_turn (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n)
    (r : Fin p) (h₁ : |d| * b w 1 ≤ 1/(4*(R:ℝ)^p))
    (hs : ∀ i : Fin n, i.val % p = r.val →
      arcDist (d*b w i.val) ≤ 1/(4*(R:ℝ)^p)) :
    |d| * B w n ≤ 1/2 := by
  have hR : 0 < (R:ℝ) := by have := hr.1; positivity
  have step (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ i+p)
      (he : |d| * b w i ≤ 1/(4*(R:ℝ)^p)) : |d| * b w j ≤ 1/4 := by
    calc
      _ ≤ |d| * ((R:ℝ)^p*b w i) :=
        mul_le_mul_of_nonneg_left (weight_stride hw hr hi hj) (abs_nonneg _)
      _ = (R:ℝ)^p*(|d| * b w i) := by ring
      _ ≤ (R:ℝ)^p*(1/(4*(R:ℝ)^p)) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 1/4 := by field_simp; ring
  have h (j : ℕ) (hj : j < n) : |d| * b w j ≤ 1/4 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hb : j ≤ p
      · exact step 1 j le_rfl (by omega) h₁
      obtain ⟨i,hi,hij,hji,he⟩ := preceding_residue r (by omega : p < j)
      have hsmall : |d*b w i| ≤ 1/2 := by
        rw [abs_mul,abs_of_nonneg (b_nonneg hw i)]
        exact (ih i hij (by omega)).trans (by norm_num)
      have ha : arcDist (d*b w i) ≤ 1/(4*(R:ℝ)^p) := hs ⟨i,by omega⟩ he
      rw [arcDist_eq hsmall,abs_mul,abs_of_nonneg (b_nonneg hw i)] at ha
      exact step i j hi hji ha
  exact (h (n-1) (by omega)).trans (by norm_num)

/-- No relation between the two witnessing centers is needed here. -/
theorem cluster_difference (w : Weight) (hm : 2*m+2 ≤ n)
    (hu : misses (angles w n u) ξ (W/n) ≤ m)
    (hv : misses (angles w n v) ζ (W/n) ≤ m) :
    Cluster w n (2*m) (2*W) (u-v) := by
  let G := arcSet (angles w n u) ξ (W/n)
  let H := arcSet (angles w n v) ζ (W/n)
  change n - G.card ≤ m at hu
  change n - H.card ≤ m at hv
  have hcard : n ≤ (G ∩ H).card + 2*m := by
    have hc : (G ∪ H).card ≤ n := by simpa using card_le_univ (G ∪ H)
    have := card_union_add_card_inter G H
    omega
  refine ⟨(G ∩ H).image Fin.val,?_,?_,?_,ξ-ζ,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr i.isLt
  · rw [card_image_of_injective _ Fin.val_injective]
    omega
  · rwa [card_image_of_injective _ Fin.val_injective]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    let a := u*b w i-ξ
    let c := v*b w i-ζ
    have ha : |a-round a| ≤ W/n := arc_mem.mp h₁
    have hc : |c-round c| ≤ W/n := arc_mem.mp h₂
    refine ⟨round a - round c,?_⟩
    rw [Int.cast_sub, show (u-v)*b w i-(ξ-ζ)-((round a:ℝ)-round c) =
      (a-round a)-(c-round c) by dsimp [a,c]; ring]
    exact (abs_sub _ _).trans ((add_le_add ha hc).trans_eq (by ring))

#print axioms weight_stride
#print axioms sampled_half_turn
#print axioms cluster_difference
end A403329Cofinite
