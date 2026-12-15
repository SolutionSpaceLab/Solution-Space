import A403329CofiniteLink
import A403329CofiniteSeed
import A403329CofiniteClosed

namespace A403329Cofinite
open A403329 C

/-- (29) for every permissible finite or infinite continuation. -/
theorem window29 {w : Weight} (hw : Initial w) (ht : Tail w)
    {k : ℕ} (hk : 8 ≤ k) {d : ℤ} (hlo : 8 ≤ d) (hhi : d ≤ 8 + 6*w (k-1)) :
    ∃ x, IsPerm k x ∧ score w k x = d := by
  have h := propagate hw ht (initial hw) closed hk
  apply to_score (by omega : 5 ≤ k)
  exact h standard [(0,192)] Entry.r139 (0,192) (by simp) d (by unfold Inside; dsimp; omega)

/-- Complete spectrum, with the ratio bound imposed after the translation. -/
theorem theoremC (w : Weight) (c : ℤ) (hw : Initial (fun i => w i + c))
    (ht : Tail (fun i => w i + c)) (d : ℕ) :
    Present w d ↔ d ≠ 3 ∧ d ≠ 7 := by
  rw [← translate_present w c]
  by_cases hd : d < 8
  · exact small hw ht d hd
  have h := weight_bound hw ht (by omega : 7 ≤ (d+8)-1)
  constructor
  · omega
  intro _
  exact ⟨d+8,by omega,window29 hw ht (by omega) (by omega) (by dsimp at *; omega)⟩

#print axioms window29
#print axioms theoremC
end A403329Cofinite
