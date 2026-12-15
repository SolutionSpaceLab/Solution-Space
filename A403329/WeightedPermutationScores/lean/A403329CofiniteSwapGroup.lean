import A403329CofiniteSwapBlock

/-! Iterate disjoint groups by induction on the outer set. -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

variable {θ : Fin n → ℝ} {s G O : Finset (Fin n)} {h : ℕ}

theorem damp_groups (hh : 0 < h) (ho : O ⊆ s) (hg : G ⊆ s)
    (hdis : ∀ i ∈ O, i ∉ G) (hc : h*O.card ≤ G.card)
    (hs : 16*h*(n-s.card + (h+1)*O.card) ≤ n)
    (hx : ∀ i ∈ O, ∀ j ∈ G, 32*(h:ℝ) ≤ n*arcDist (θ i-θ j)) :
    Damps θ s ((2/(h:ℝ))^O.card) := by
  induction O using Finset.induction_on generalizing s G with
  | empty => simpa using damp_trivial θ s
  | @insert i O hi ih =>
    rw [card_insert_of_not_mem hi,Nat.mul_succ] at hc hs
    obtain ⟨H,hHG,hH⟩ := exists_subset_card_eq (show h ≤ G.card by omega)
    have hi' := mem_insert_self i O
    have his := ho hi'
    have hH' := hHG.trans hg
    have hiH : i ∉ H := fun e => hdis i hi' (hHG e)
    let t := s \ insert i H
    have htt : t ⊆ s := sdiff_subset
    have hit : i ∉ t := fun e => (mem_sdiff.mp e).2 (mem_insert_self _ _)
    have hHt : Disjoint H t := disjoint_left.mpr fun j hj h =>
      (mem_sdiff.mp h).2 (mem_insert_of_mem hj)
    have he : n-t.card = n-s.card+(h+1) := by
      have a : s.card ≤ n := by simpa using card_le_univ s
      have b := card_sdiff_add_card_eq_card (insert_subset his hH')
      rw [card_insert_of_not_mem hiH,hH] at b
      unfold t
      omega
    have hsize : 16*h*(n-t.card + (h+1)*O.card) ≤ n := by
      rw [he,add_assoc,add_comm (h+1)]
      exact hs
    have ht : 16*h*(n-t.card) ≤ n :=
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hsize
    rw [card_insert_of_not_mem hi,pow_succ']
    apply damp_block hh hH hiH hit hHt ht his hH' htt
      (fun j hj => hx i hi' j (hHG hj)) (by positivity)
    apply ih (G := G \ H) _ _ _ _ hsize
    · intro a ha b hb
      exact hx a (mem_insert_of_mem ha) b (mem_sdiff.mp hb).1
    · intro a ha
      have ha' : a ∈ insert i O := mem_insert_of_mem ha
      refine mem_sdiff.mpr ⟨ho ha',?_⟩
      intro e
      rcases mem_insert.mp e with rfl|e
      · exact hi ha
      exact hdis a ha' (hHG e)
    · intro a ha
      obtain ⟨ha₁,ha₂⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨hg ha₁,?_⟩
      intro e
      rcases mem_insert.mp e with rfl|e
      · exact hdis a (mem_insert_self _ _) ha₁
      exact ha₂ e
    · exact fun a ha e => hdis a (mem_insert_of_mem ha) (mem_sdiff.mp e).1
    · rw [card_sdiff hHG,hH]
      omega

theorem phi_groups {w : Weight} {u K : ℝ} (hw : StrictMono w) (hn : 2 ≤ n)
    (hh : 0 < h) (hk : 0 < K) (hk' : 2*K^16 ≤ h)
    (hdis : ∀ i ∈ O, i ∉ G) (hc : h*O.card ≤ G.card)
    (hs : 16*h*((h+1)*O.card) ≤ n)
    (hx : ∀ i ∈ O, ∀ j ∈ G,
      32*(h:ℝ) ≤ n*arcDist (angles w n u i-angles w n u j)) :
    |phi w n (u*scale w n)| * (K^O.card)^8 ≤ 1 := by
  have hd := damp_groups hh (subset_univ O) (subset_univ G) hdis hc (by simpa) hx
  rw [← le_div_iff₀ (by positivity)]
  apply phi_of_damps hw hn (by positivity)
  apply hd.mono
  have h₁ : (2:ℝ)/h ≤ 1/K^16 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hk'
  apply (pow_le_pow_left₀ (by positivity) h₁ O.card).trans_eq
  rw [div_pow,div_pow,one_pow,one_pow,← pow_mul,← pow_mul,← pow_mul]
  congr 2
  ring

#print axioms damp_groups
#print axioms phi_groups
end A403329Cofinite
