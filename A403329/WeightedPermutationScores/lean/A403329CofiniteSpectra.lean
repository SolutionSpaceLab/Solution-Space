import A403329CofiniteJumps

namespace A403329Cofinite.Blocks
open A403329 Finset

theorem full_block (r : ℕ) (hprev : Full (weights false) (p r) (h r)) :
    Full (weights false) (p r + len r) (smallJump r + h r) := by
  intro d hd hu
  have hpos := h_pos r
  have he := hprev (d % h r) (Int.emod_nonneg d hpos.ne') (Int.emod_lt_of_pos d hpos)
  have hl : d / h r ≤ f (len r) := by
    have : d < (f (len r)+1)*h r := by unfold smallJump at hu; linarith
    exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul hpos this)
  have hm := block (show 4 ≤ len r by have := len_ge r; omega)
    (regular_block false r) (Int.ediv_nonneg hd hpos.le) hl
  simpa only [Int.emod_add_ediv] using combine he hm

theorem last_pair (w : Weight) (i : ℕ) :
    AtLength (fun j => w (i+j)) 2 (w (i+1)-w i) :=
  ⟨front 0,front_perm 0,swap_score (fun j => w (i+j)) 0⟩

theorem extra (r : ℕ) :
    AtLength (fun i => weights false (p r+len r+i)) 2 (smallJump r) := by
  have h := last_pair (weights false) (p r+len r)
  rw [weights_step,add_sub_cancel_left] at h
  have he : delta false (p r+len r+1) = smallJump r := delta_at false r
  rwa [he] at h

theorem carry {w : Weight} {m : ℕ} {J K H : ℤ} (hb : Full w m (J+H))
    (hh : 0 < H) (hj : K < 2*J) (pair : AtLength (fun i => w (m+i)) 2 J) :
    Full w (m+2) K := by
  intro d hd hu
  by_cases hd' : d < J
  · exact grow (hb d hd (by omega)) (by omega)
  have he := combine (hb (d-J) (by omega) (by omega)) pair
  rwa [sub_add_cancel] at he

theorem full_round (r : ℕ) : Full (weights false) (p r) (h r) := by
  induction r with
  | zero =>
    intro d hd hu
    rw [h] at hu
    rw [p]
    exact ⟨[],List.Perm.refl _,by simp [score];omega⟩
  | succ r ih =>
    rw [next,last]
    exact carry (full_block r ih) (h_pos r) (jump_double r) (extra r)

theorem all_scores (d : ℕ) : Present (weights false) d := by
  have hp := p_ge (d+1)
  have hh := h_ge (d+1)
  exact ⟨p (d+1),by omega,full_round (d+1) d (by omega) (by omega)⟩

theorem before_jump (bad : Bool) (r i : ℕ) (hi : i < last r) :
    delta bad i ≤ h r := by
  have hm := delta_mono bad (show i ≤ last r-1 by omega)
  rwa [ordinary bad (r := r) (i := last r-1) (by have := next_gt r; omega)
    (by have := last_ge r; omega)] at hm

theorem empty_block (r : ℕ) (d : ℤ)
    (hl : h r * f (last r) < d) (hu : d < h (r+1)) : ¬ Present (weights true) d := by
  have hn := last_ge r
  apply permanent_gap (increasing true) (show 0 < last r by omega)
  · apply lt_of_le_of_lt _ hl
    apply step_bound (increasing true) _ (rev_perm _)
    intro i hi hi'
    rw [delta_eq_step _ hi]
    exact before_jump true r i hi'
  intro j hj
  rw [delta_eq_step _ (by omega)]
  have hm := delta_mono true hj
  rw [delta_at] at hm
  exact hu.trans_le hm

theorem long_gaps (L : ℕ) : ∃ a : ℕ, L ≤ a ∧ ∀ d : ℕ, a ≤ d → d < a+L →
    ¬ Present (weights true) d := by
  have hn := last_ge L
  have he := h_ge L
  have ht : 0 ≤ f (last L) := nonneg (w := unitW) (fun _ _ h => Int.ofNat_lt.mpr h)
    (rev_perm _)
  let a := h L * f (last L)
  have ha : 0 ≤ a := mul_nonneg (h_pos L).le ht
  have hb : (L:ℤ)+1 ≤ h L * last L :=
    he.trans (le_mul_of_one_le_right (h_pos L).le (by omega))
  have hc : (L:ℤ) ≤ a := by
    have h0 : 2 ≤ last L := by unfold last; have := len_ge L; omega
    have h1 : (1:ℤ) ≤ f (last L) := by
      have e := cubic (last L)
      have h2 : (2:ℤ) ≤ last L := by omega
      nlinarith only [e, h2,mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (last L : ℤ)),
        mul_nonneg (sub_nonneg.mpr h2) (Int.natCast_nonneg (last L))]
    exact le_trans (by omega : (L:ℤ) ≤ h L) (le_mul_of_one_le_right (h_pos L).le h1)
  refine ⟨a.toNat+1,by omega,fun d hd hu => empty_block L d (by change a < _; omega) ?_⟩
  rw [h,mul_add]
  change (d:ℤ) < a + _
  omega

end A403329Cofinite.Blocks
