import A403329CofiniteBlocks

/-! Section 6. Round r starts at p r and ends at last r.
The flag true selects the sequence with gaps. -/
namespace A403329Cofinite.Blocks
open Finset A403329

def p : ℕ → ℕ
  | 0 => 0
  | r+1 => p r + 16*(p r+1)^2 + 2
def len (r : ℕ) := 16*(p r+1)^2
def last (r : ℕ) := p r + len r + 1
def h : ℕ → ℤ
  | 0 => 1
  | r+1 => h r * (f (last r) + last r)
def smallJump (r : ℕ) := h r * f (len r)
def jumpAt (bad : Bool) (r : ℕ) := if bad then h (r+1) else smallJump r

theorem next (r : ℕ) : p (r+1) = last r + 1 := rfl
theorem len_ge (r : ℕ) : 16 ≤ len r := by
  have : 1 ≤ (p r+1)^2 := one_le_pow₀ (by omega)
  unfold len
  omega
theorem next_gt (r : ℕ) : p r < last r := by unfold last; omega
theorem p_mono : StrictMono p := strictMono_nat_of_lt_succ fun r => by
  rw [next]; have := next_gt r; omega
theorem last_mono : StrictMono last := strictMono_nat_of_lt_succ fun r => by
  have := next_gt (r+1); rw [next] at this; omega
theorem p_ge (r : ℕ) : r ≤ p r := p_mono.id_le _
theorem last_ge (r : ℕ) : r < last r := (p_ge r).trans_lt (next_gt r)

set_option maxHeartbeats 1600000 in
theorem jump_facts (r : ℕ) :
    ((p r:ℤ)+1) * last r ≤ f (len r) ∧
    f (len r) < f (last r) + last r ∧
    ((p r:ℤ)+1) * (f (last r) + last r - f (len r)) < f (len r) := by
  have h1 := cubic (len r)
  have h2 := cubic (last r)
  have h3 := congrArg (fun x : ℤ => ((p r : ℤ)+1)*x) h1
  have h4 := congrArg (fun x : ℤ => ((p r : ℤ)+1)*x) h2
  simp only [last, len] at *
  generalize p r = u at *
  push_cast at *
  have a : (0:ℤ) ≤ u := Int.natCast_nonneg _
  have b : (0:ℤ) ≤ (u : ℤ)^2 := pow_nonneg a _
  have c : (0:ℤ) ≤ (u : ℤ)^3 := pow_nonneg a _
  have d : (0:ℤ) ≤ (u : ℤ)^4 := pow_nonneg a _
  have e : (0:ℤ) ≤ (u : ℤ)^5 := pow_nonneg a _
  have g : (0:ℤ) ≤ (u : ℤ)^6 := pow_nonneg a _
  refine ⟨?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4,a,b,c,d,e,g]

theorem f_ge (r : ℕ) : 1 ≤ f (len r) := by
  have := last_ge r
  exact le_trans (one_le_mul_of_one_le_of_one_le (by omega) (by omega)) (jump_facts r).1

theorem h_pos (r : ℕ) : 0 < h r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [h]
    exact mul_pos ih (by have := f_ge r; have := (jump_facts r).2.1; omega)

theorem jump_lower (r : ℕ) : h r ≤ smallJump r :=
  le_mul_of_one_le_right (h_pos r).le (f_ge r)

theorem jump_lt (r : ℕ) : smallJump r < h (r+1) := by
  rw [smallJump,h]
  exact mul_lt_mul_of_pos_left (jump_facts r).2.1 (h_pos r)

theorem jump_diff (r : ℕ) : ((p r:ℤ)+1)*(h (r+1)-smallJump r) < smallJump r := by
  have := mul_lt_mul_of_pos_left (jump_facts r).2.2 (h_pos r)
  rw [smallJump,h]
  linarith only [this]

theorem jump_double (r : ℕ) : h (r+1) < 2*smallJump r := by
  have hu := jump_lt r
  nlinarith only [jump_diff r,mul_nonneg (Int.natCast_nonneg (p r)) (sub_nonneg.mpr hu.le)]

theorem h_ge (r : ℕ) : (r:ℤ)+1 ≤ h r := by
  induction r with
  | zero => decide
  | succ r ih => have := (jump_lower r).trans_lt (jump_lt r); omega

theorem jump_bounds (bad : Bool) (r : ℕ) :
    smallJump r ≤ jumpAt bad r ∧ jumpAt bad r ≤ h (r+1) := by
  cases bad <;> simp [jumpAt,(jump_lt r).le]

def roundOf (i : ℕ) := Nat.find (show ∃ r, i ≤ last r from ⟨i,(last_ge i).le⟩)
def delta (bad : Bool) (i : ℕ) : ℤ :=
  let r := roundOf i
  if i = last r then jumpAt bad r else h r
def weights (bad : Bool) (n : ℕ) := ∑ i ∈ range n, delta bad (i+1)

theorem in_round (i : ℕ) : p (roundOf i) ≤ i ∧ i ≤ last (roundOf i) := by
  refine ⟨?_, Nat.find_spec (show ∃ r, i ≤ last r from ⟨i,(last_ge i).le⟩)⟩
  have hh : ∀ r < roundOf i, ¬i ≤ last r := fun r hr =>
    Nat.find_min (show ∃ r, i ≤ last r from ⟨i,(last_ge i).le⟩) hr
  cases he : roundOf i with
  | zero => rw [p]; omega
  | succ r => rw [next]; have := hh r (by omega); omega

theorem round_eq {r i : ℕ} (hl : p r ≤ i) (hu : i ≤ last r) : roundOf i = r := by
  have hm := in_round i
  apply le_antisymm (Nat.find_min' (show ∃ r, i ≤ last r from ⟨i,(last_ge i).le⟩) hu)
  by_contra! h
  have := p_mono.monotone (show roundOf i + 1 ≤ r from h)
  rw [next] at this
  omega

theorem delta_at (bad : Bool) (r : ℕ) : delta bad (last r) = jumpAt bad r := by
  simp [delta,round_eq (next_gt r).le le_rfl]

theorem ordinary (bad : Bool) {r i : ℕ} (hl : p r ≤ i) (hu : i < last r) :
    delta bad i = h r := by simp [delta,round_eq hl hu.le,hu.ne]

theorem delta_lower (bad : Bool) (i : ℕ) : h (roundOf i) ≤ delta bad i := by
  simp only [delta]
  split
  · exact (jump_lower _).trans (jump_bounds _ _).1
  exact le_rfl

theorem delta_pos (bad : Bool) (i : ℕ) : 0 < delta bad i :=
  (h_pos _).trans_le (delta_lower _ _)

theorem delta_mono (bad : Bool) : Monotone (delta bad) := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨hl,hu⟩ := in_round i
  rcases hu.eq_or_lt with he|he
  · have he' : roundOf (i+1) = roundOf i + 1 := by
      apply round_eq
      · rw [next]; omega
      · have := next_gt (roundOf i+1); rw [next] at this; omega
    apply le_trans _ (delta_lower bad (i+1))
    rw [he', show delta bad i = jumpAt bad (roundOf i) by simp only [delta, if_pos he]]
    exact (jump_bounds bad _).2
  rw [ordinary bad hl he]
  have hm := delta_lower bad (i+1)
  rwa [round_eq (r := roundOf i) (by omega) (by omega)] at hm

theorem weights_step (bad : Bool) (i : ℕ) :
    weights bad (i+1) = weights bad i + delta bad (i+1) := sum_range_succ _ _

theorem delta_eq_step (bad : Bool) {i : ℕ} (hi : 0 < i) :
    step (weights bad) i = delta bad i := by
  cases i with
  | zero => omega
  | succ i => rw [step,weights_step,Nat.add_sub_cancel,add_sub_cancel_left]

theorem increasing (bad : Bool) : StrictMono (weights bad) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [weights_step]
  exact lt_add_of_pos_right _ (delta_pos _ _)

theorem delta_large (bad : Bool) (r : ℕ) (i : ℕ) (hi : p r ≤ i) :
    (r:ℤ)+1 ≤ delta bad i := by
  apply le_trans _ (delta_lower bad i)
  apply le_trans _ (h_ge _)
  have h : r ≤ roundOf i := by
    by_contra! h
    have := p_mono.monotone (show roundOf i+1 ≤ r from h)
    rw [next] at this
    have := in_round i
    omega
  omega

theorem regular_block (bad : Bool) (r i : ℕ) (hi : i < len r) :
    weights bad (p r+i) = h r*i + weights bad (p r) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, weights_step, ordinary bad (r := r) (by omega)
      (by unfold last; omega),ih (by omega)]
    push_cast
    ring

end A403329Cofinite.Blocks
