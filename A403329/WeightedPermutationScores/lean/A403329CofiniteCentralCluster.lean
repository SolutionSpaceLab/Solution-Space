import A403329CofiniteCentralSeparation

/-! On a half-turn the extreme two good positions control the frequency.
No subsampling of the weight sequence is needed here. -/
noncomputable section
open Finset
namespace A403329Cofinite
variable {w : Weight} {n m R : ℕ}

private theorem span_ratio (hw : StrictMono w) (hr : Ratio w R) {i j : ℕ}
    (hij : i < j) (hi : i ≤ m) (hj : n ≤ j+1+m) :
    B w n ≤ (b w 1+1)*((R:ℝ)^m)^2*(b w j-b w i) := by
  have hR : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by have := hr.1; omega)
  have hp := one_le_pow₀ (n := m) hR
  have hd : 1 ≤ b w j - b w i := by
    have := hw hij
    unfold b
    exact_mod_cast (show 1 ≤ base w j - base w i by unfold base; omega)
  have hbi : b w i ≤ b w 1*(R:ℝ)^m := by
    apply ((b_strict hw).monotone (show i ≤ m+1 by omega)).trans
    simpa using exponential hw hr (by omega : 1 ≤ m+1)
  have hb : ∀ t : ℕ, b w (j+t) ≤ (R:ℝ)^t*b w j := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (b_bound hr (by omega)).trans (mul_le_mul_of_nonneg_left ih (by positivity))
  have hj' : b w j ≤ (b w 1+1)*(R:ℝ)^m*(b w j-b w i) := by
    have a := mul_le_mul_of_nonneg_left hd
      (mul_nonneg (b_nonneg hw 1) (show 0 ≤ (R:ℝ)^m by positivity))
    have d := mul_le_mul_of_nonneg_right hp (show 0 ≤ b w j-b w i by linarith)
    linarith only [hbi,a,d]
  calc
    _ ≤ b w (j+m) := (b_strict hw).monotone (by omega)
    _ ≤ _ := (hb m).trans ((mul_le_mul_of_nonneg_left hj' (by positivity)).trans_eq (by ring))

theorem cluster_span (hw : StrictMono w) (hr : Ratio w R) (G : Finset ℕ)
    (hg : G ⊆ range n) (hc : 2 ≤ G.card) (hm : n ≤ G.card + m) :
    ∃ i ∈ G, ∃ j ∈ G, i < j ∧
      B w n ≤ (b w 1+1)*((R:ℝ)^m)^2*(b w j-b w i) := by
  have h : G.Nonempty := card_pos.mp (by omega)
  let i := G.min' h
  let j := G.max' h
  have hi : i ∈ G := min'_mem _ _
  have hj : j ∈ G := max'_mem _ _
  have hsub : G ⊆ Icc i j := fun x hx => mem_Icc.mpr
    ⟨G.min'_le _ hx,G.le_max' _ hx⟩
  have hlen := card_le_card hsub
  rw [Nat.card_Icc] at hlen
  have htop := mem_range.mp (hg hj)
  exact ⟨i,hi,j,hj,by omega,span_ratio hw hr (by omega) (by omega) (by omega)⟩

def Cluster (w : Weight) (n m : ℕ) (W u : ℝ) : Prop :=
  ∃ G : Finset ℕ, G ⊆ range n ∧ 2 ≤ G.card ∧ n ≤ G.card + m ∧
    ∃ ξ : ℝ, ∀ i ∈ G, ∃ k : ℤ, |u*b w i-ξ-k| ≤ W/n

theorem cluster_width (hw : StrictMono w) (hr : Ratio w R) (hn : 2 ≤ n)
    {u W : ℝ} (hu : 0 ≤ u) (hu' : u*B w n ≤ 1/2) (hg : Cluster w n m W u) :
    n*u*B w n ≤ (2*W*(b w 1+1))*((R:ℝ)^m)^2 := by
  obtain ⟨G,hg,hc,hm,ξ,hξ⟩ := hg
  obtain ⟨i,hi,j,hj,hij,hB⟩ := cluster_span hw hr G hg hc hm
  obtain ⟨k,hk⟩ := hξ i hi
  obtain ⟨l,hl⟩ := hξ j hj
  have hΔ : 0 < b w j-b w i := sub_pos.mpr (b_strict hw hij)
  have htop : b w j ≤ B w n := (b_strict hw).monotone (by have := mem_range.mp (hg hj); omega)
  have hsmall : |u*(b w j-b w i)| ≤ 1/2 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by linarith [b_nonneg hw i] : b w j-b w i ≤ B w n)
      hu).trans hu'
  have hwrap := fundamental _ hsmall (l-k)
  have hd : u*(b w j-b w i) ≤ W/n+W/n := by
    apply (le_abs_self _).trans (hwrap.trans _)
    rw [show u*(b w j-b w i)-↑(l-k) = (u*b w j-ξ-l)-(u*b w i-ξ-k) by push_cast; ring]
    exact (abs_sub _ _).trans (add_le_add hl hk)
  have hn' : (0:ℝ) < n := by positivity
  rw [← add_div, le_div_iff₀ hn'] at hd
  have hf : 0 ≤ (b w 1+1)*((R:ℝ)^m)^2 :=
    mul_nonneg (by linarith [b_nonneg hw 1]) (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left hB (show 0 ≤ (n:ℝ)*u by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hd hf]

#print axioms cluster_span
#print axioms cluster_width
end A403329Cofinite