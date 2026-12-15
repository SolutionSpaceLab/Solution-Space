import A403329CofiniteCentralFar
import A403329CofiniteCentralNearby

/-! Hudi He / Solution Space. A403329 research B, standard labels.
One integrated tail estimate suffices at the prescribed radius. -/
noncomputable section
namespace A403329Cofinite
variable {w : Weight} {R : ℕ}

theorem central_of_tail (hw : StrictMono w) (ht : TailBudget w R) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ m : ℤ, |argument w n m| ≤ radius R →
      lower (radius R)/2 ≤ scale w n * probZ w n m := by
  obtain ⟨δ,hd,M,hM,ho⟩ := oscillation hw ht
  obtain ⟨η,he,hi⟩ := window_sites hw R
  let h := min δ η
  obtain ⟨K,hK,hb⟩ := hi h (lt_min hd he) (min_le_right _ _)
  refine ⟨M+K,by omega,fun n hn m hm => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨hL,hs⟩ := hb n (by omega)
  obtain ⟨k,hk,hp⟩ := good_site hw hn₂ hL m (hs m hm)
  have hkm := ((sites_mem _ _ _).mp hk).trans (mul_le_mul_of_nonneg_right
    (min_le_left δ η) (scale_pos hw hn₂).le)
  have hdiff := ho n (by omega) k m hkm
  linarith only [hdiff,hp,lower_pos R,mul_le_mul_of_nonneg_left
    (le_abs_self (probZ w n k - probZ w n m)) (scale_pos hw hn₂).le]

theorem count_of_tail (hw : StrictMono w) (ht : TailBudget w R) :
    ∃ N ≥ 2, CountBound w R N := by
  obtain ⟨N,hN,hc⟩ := central_of_tail hw ht
  refine ⟨N,hN,fun n hn d hd => ?_⟩
  have he := hc n hn _ (central_argument hw (hN.trans hn) hd)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [prob_mass, ← mul_div_assoc, le_div_iff₀ hf] at he
  have hs := scale_pos hw (hN.trans hn)
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

theorem cover_of_tail (hw : StrictMono w) (hr : Ratio w R) (ht : TailBudget w R) :
    ∃ N ≥ 2, CountBound w R N ∧ ∀ d : ℕ, threshold w R N ≤ d → Present w d := by
  obtain ⟨N,hN,hb⟩ := count_of_tail hw ht
  exact ⟨N,hN,hb,fun _ => cover_from hw hr hN hb⟩

theorem theoremA_of_tail (hw : StrictMono w) (hr : Ratio w R)
    (ht : Primitive w → TailBudget w R) : Cofinite w ↔ Primitive w := by
  refine ⟨necessary,fun hp => ?_⟩
  obtain ⟨N,_,_,h⟩ := cover_of_tail hw hr (ht hp)
  exact ⟨threshold w R N,h⟩

theorem growth_of_tail (hw : StrictMono w) (hr : Ratio w R)
    (ht : TailBudget w R) : Superpoly w := by
  obtain ⟨N,hN,hb⟩ := count_of_tail hw ht
  exact growth hw hr hN hb

theorem central_of_regions (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hnear : NearEstimates w R) (hout : OuterLayers w R) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ m : ℤ, |argument w n m| ≤ radius R →
      lower (radius R)/2 ≤ scale w n * probZ w n m :=
  central_of_tail hw (tail_of_regions hw hr hp hnear (far_of_layers hw hout))

theorem theoremA_of_regions (hw : StrictMono w) (hr : Ratio w R)
    (hnear : NearEstimates w R) (hout : Primitive w → OuterLayers w R) :
    Cofinite w ↔ Primitive w :=
  theoremA_of_tail hw hr fun hp =>
    tail_of_regions hw hr hp hnear (far_of_layers hw (hout hp))

theorem growth_of_regions (hw : StrictMono w) (hr : Ratio w R) (hp : Primitive w)
    (hnear : NearEstimates w R) (hout : OuterLayers w R) : Superpoly w :=
  growth_of_tail hw hr (tail_of_regions hw hr hp hnear (far_of_layers hw hout))

#print axioms central_of_regions
#print axioms theoremA_of_regions
#print axioms growth_of_regions
#print axioms central_of_tail
#print axioms count_of_tail
#print axioms cover_of_tail
#print axioms theoremA_of_tail
#print axioms growth_of_tail
end A403329Cofinite