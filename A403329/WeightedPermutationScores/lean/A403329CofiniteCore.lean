import A403329
import Mathlib.Data.Int.GCD

/-! Integer spectra, with the zero-based permutation convention of H. He's
A403329. The length in this file counts labels, including label zero. -/
namespace A403329Cofinite
open A403329 Finset

abbrev Weight := ℕ → ℤ
def base (w : Weight) (i : ℕ) := w i - w 0
def step (w : Weight) (i : ℕ) := w i - w (i-1)

def score (w : Weight) (n : ℕ) (x : Row) : ℤ :=
  ∑ i ∈ range n, offset x i * w (n-1-i)
def mass (w : Weight) (n : ℕ) (d : ℤ) : ℕ := (witnesses n (score w n) d).card
def Present (w : Weight) (d : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ x, IsPerm n x ∧ score w n x = d
def Cofinite (w : Weight) : Prop := ∃ F : ℕ, ∀ d : ℕ, F ≤ d → Present w d
def Primitive (w : Weight) : Prop :=
  ∀ g : ℕ, (∀ i : ℕ, 0 < i → (g : ℤ) ∣ step w i) → g = 1

variable {w : Weight} {k n : ℕ} {x : Row} {d : ℤ}

theorem perms_card (k : ℕ) : (perms k).card = k.factorial := by
  rw [perms, List.toFinset_card_of_nodup (List.nodup_permutations _ List.nodup_range),
    List.length_permutations, List.length_range]

theorem mem_wit : x ∈ witnesses n (score w n) d ↔ IsPerm n x ∧ score w n x = d := by
  simp [witnesses]

theorem mass_pos : 0 < mass w n d ↔ ∃ x, IsPerm n x ∧ score w n x = d := by
  simp only [mass, card_pos, Finset.Nonempty, mem_wit]

theorem affine (w : Weight) (a c : ℤ) (hx : IsPerm n x) :
    score (fun i => a * w i + c) n x = a * score w n x := by
  unfold score
  simp_rw [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, offset_total hx,
    zero_mul, add_zero, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem translate (w : Weight) (c : ℤ) (hx : IsPerm n x) :
    score (fun i => w i + c) n x = score w n x := by simpa using affine w 1 c hx

theorem normalize (w : Weight) (hx : IsPerm n x) :
    score (base w) n x = score w n x := by
  simpa [base, sub_eq_add_neg] using translate w (-w 0) hx

theorem affine_mass (w : Weight) {a : ℤ} (ha : a ≠ 0) (c : ℤ) (n : ℕ) (d : ℤ) :
    mass (fun i => a * w i + c) n (a*d) = mass w n d := by
  unfold mass
  congr 1
  ext x
  rw [mem_wit, mem_wit]
  exact and_congr_right fun h => by rw [affine w a c h, mul_right_inj' ha]

theorem parts (w : Weight) (hx : IsPerm (n+1) x) :
    score w (n+1) x = ∑ i ∈ range n, partialSum (offset x) i * step w (n-i) := by
  have e : score w (n+1) x = conv (partialSum (offset x)) (diff w) n := by
    simpa only [score, Nat.add_sub_cancel, conv] using by_parts (offset x) w n
  have h : partialSum (offset x) n = 0 := offset_total hx
  rw [e, conv, sum_range_succ, h, zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n-i = n-i-1+1 by omega, diff_succ, step, Nat.add_sub_cancel]

theorem step_pos (hw : StrictMono w) (hi : 0 < k) : 0 < step w k :=
  sub_pos.mpr (hw (by omega))

theorem summand_nonneg (hw : StrictMono w) (hx : IsPerm (n+1) x)
    (i : ℕ) (hi : i ∈ range n) : 0 ≤ partialSum (offset x) i * step w (n-i) := by
  have := mem_range.mp hi
  exact mul_nonneg (offset_sum hx (by omega : i+1 ≤ n+1)) (step_pos hw (by omega)).le

theorem nonneg (hw : StrictMono w) (hx : IsPerm n x) : 0 ≤ score w n x := by
  cases n with
  | zero => simp [score]
  | succ k => rw [parts w hx]; exact sum_nonneg (summand_nonneg hw hx)

theorem moved_head (hw : StrictMono w) (hx : IsPerm (n+1) x) (hm : idx x 0 ≠ 0) :
    step w n ≤ score w (n+1) x := by
  have := hx.lt (Nat.zero_lt_succ n)
  rw [parts w hx]
  have le := single_le_sum (summand_nonneg hw hx) (mem_range.mpr (by omega : 0 < n))
  simp only [partialSum, sum_range_one, offset, Nat.cast_zero, sub_zero, tsub_zero] at le
  exact (le_mul_of_one_le_left (step_pos hw (by omega : 0 < n)).le
    (by omega : (1 : ℤ) ≤ idx x 0)).trans le

theorem embed (w : Weight) (hx : IsPerm k x) (r : ℕ) :
    score w (r+k) (pad r x) = score w k x := by
  rw [score, sum_range_add, score]
  have hz : (∑ i ∈ range r, offset (pad r x) i * w (r+k-1-i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [offset, idx_pad_lt _ (mem_range.mp hi), sub_self, zero_mul]
  rw [hz, zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [offset, idx_pad_add _ _ (by rw [hx.len]; exact mem_range.mp hi),
    show r+k-1-(r+i) = k-1-i by omega, offset]
  push_cast
  ring

theorem swap_score (w : Weight) (t : ℕ) : score w (t+2) (front t) = step w (t+1) := by
  rw [score, sum_range_succ', sum_range_succ' (fun i => offset (front t) (i+1) *
    w (t+2-1-(i+1))) t]
  have hz : (∑ i ∈ range t, offset (front t) (i+2) * w (t+2-1-(i+2))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [front_offset t (mem_range.mp hi), zero_mul]
  rw [hz, step]
  norm_num [offset, show idx (front t) 1 = 0 by rfl]
  ring

theorem step_present (w : Weight) {i : ℕ} (hi : 0 < i) : Present w (step w i) := by
  cases i with
  | zero => omega
  | succ i => exact ⟨i+2, by omega, front i, front_perm i, swap_score w i⟩

theorem common_iff (w : Weight) (g : ℤ) :
    (∀ i : ℕ, 0 < i → g ∣ step w i) ↔ (∀ d : ℤ, Present w d → g ∣ d) := by
  constructor
  · rintro h d ⟨_ | n,hn,x,hx,rfl⟩
    · omega
    rw [parts w hx]
    exact dvd_sum fun i hi => dvd_mul_of_dvd_right (h (n-i) (by have := mem_range.mp hi; omega)) _
  exact fun h i hi => h _ (step_present w hi)

theorem common_base (w : Weight) (g : ℤ) :
    (∀ i : ℕ, 0 < i → g ∣ step w i) ↔ ∀ i, g ∣ base w i := by
  constructor
  · intro h i
    induction i with
    | zero => simp [base]
    | succ i ih =>
      have e : base w (i+1) = step w (i+1) + base w i := by
        simp [base, step]
      rw [e]
      exact dvd_add (h _ (by omega)) ih
  intro h i _
  rw [show step w i = base w i - base w (i-1) by unfold step base; ring]
  exact dvd_sub (h _) (h _)

theorem necessary (h : Cofinite w) : Primitive w := by
  obtain ⟨F,hF⟩ := h
  intro g hg
  have hd := (common_iff w g).mp hg
  have h1 := dvd_sub (hd _ (hF (F+1) (by omega))) (hd _ (hF F le_rfl))
  have := Int.eq_one_of_dvd_one (Int.natCast_nonneg g) (by simpa using h1)
  omega

theorem pad_subset (w : Weight) (d : ℤ) (r k : ℕ) :
    (witnesses k (score w k) d).image (pad r) ⊆ witnesses (r+k) (score w (r+k)) d := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  obtain ⟨h,e⟩ := mem_wit.mp hq
  exact mem_wit.mpr ⟨h.pad _, (embed w h _).trans e⟩

theorem mass_mono (w : Weight) (d : ℤ) : Monotone (fun n => mass w n d) := by
  intro k n h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h
  have := card_le_card (pad_subset w d r k)
  rwa [card_image_of_injective _ (pad_inj _)] at this

theorem birth (w : Weight) (t : ℕ) :
    mass w (t+1) (step w (t+1)) < mass w (t+2) (step w (t+1)) := by
  have h := pad_subset w (step w (t+1)) 1 (t+1)
  rw [show 1+(t+1) = t+2 by omega] at h
  have ne : ¬ witnesses (t+2) (score w (t+2)) (step w (t+1)) ⊆
      (witnesses (t+1) (score w (t+1)) (step w (t+1))).image (pad 1) := by
    intro hs
    obtain ⟨x,_,hx⟩ := mem_image.mp (hs (mem_wit.mpr ⟨front_perm t, swap_score w t⟩))
    have := idx_pad_lt x (by decide : 0 < 1)
    rw [hx, front_head] at this
    contradiction
  have := card_lt_card (show _ ⊂ _ from ⟨h,ne⟩)
  rwa [card_image_of_injective _ (pad_inj _)] at this

theorem stable (hw : StrictMono w) (_hk : 0 < k)
    (ht : ∀ j, k ≤ j → d < step w j) {u : ℤ} (hu : u ≤ d) (hn : k ≤ n) :
    mass w n u = mass w k u := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have e : witnesses (1+n) (score w (1+n)) u =
        (witnesses n (score w n) u).image (pad 1) := by
      refine Subset.antisymm ?_ (pad_subset w u 1 n)
      intro x hx
      obtain ⟨h,s⟩ := mem_wit.mp hx
      have h0 : idx x 0 = 0 := by
        by_contra h0
        rw [Nat.add_comm 1] at s h
        have low := moved_head hw h h0
        rw [s] at low
        exact not_le.mpr (ht n hn) (low.trans hu)
      obtain ⟨q,hq,rfl⟩ := unpad h (fun i hi => by rwa [show i = 0 by omega])
      exact mem_image.mpr ⟨q,mem_wit.mpr ⟨hq,(embed w hq 1).symm.trans s⟩,rfl⟩
    rw [Nat.add_comm 1] at e
    rw [← ih, mass, e, card_image_of_injective _ (pad_inj _)]
    rfl

/-- A monotone integer count has a finite limit iff it is bounded. -/
def FiniteAt (w : Weight) (d : ℤ) := ∃ M : ℕ, ∀ n, mass w n d ≤ M

theorem finite_iff_constant (w : Weight) (d : ℤ) :
    FiniteAt w d ↔ ∃ k, ∀ n, k ≤ n → mass w n d = mass w k d := by
  constructor
  · rintro ⟨M,hM⟩
    classical
    have he : ∃ b : ℕ, ∀ n, mass w n d ≤ b := ⟨M,hM⟩
    let b := Nat.find he
    have ht : ∀ n, mass w n d ≤ b := Nat.find_spec he
    have h : ∃ k, mass w k d = b := by
      by_contra! hh
      have hlt : b-1 < Nat.find he := by have := ht 0; have := hh 0; change b-1 < b; omega
      exact Nat.find_min he hlt (fun n => by have := ht n; have := hh n; omega)
    obtain ⟨k,hk⟩ := h
    exact ⟨k,fun n hn => le_antisymm ((ht n).trans_eq hk.symm) (mass_mono w d hn)⟩
  rintro ⟨k,hk⟩
  refine ⟨mass w k d,fun n => ?_⟩
  rcases le_total n k with h|h
  · exact mass_mono w d h
  exact (hk n h).le

theorem finite_iff_steps (hw : StrictMono w) :
    (∀ u : ℕ, FiniteAt w u) ↔ ∀ d : ℕ, ∃ k, ∀ i, k ≤ i → (d : ℤ) < step w i := by
  constructor
  · intro ha d
    have h : ∃ k, ∀ n, k ≤ n → ∀ u : ℕ, u ≤ d → mass w n u = mass w (n+1) u := by
      induction d with
      | zero =>
        obtain ⟨k,hk⟩ := (finite_iff_constant w 0).mp (by simpa using ha 0)
        refine ⟨k,fun n hn u hu => ?_⟩
        have : u = 0 := by omega
        simpa [this] using (hk n hn).trans (hk (n+1) (by omega)).symm
      | succ d ih =>
        obtain ⟨l,hl⟩ := ih
        obtain ⟨k,hk⟩ := (finite_iff_constant w (↑(d+1 : ℕ))).mp (ha _)
        refine ⟨max l k, fun n hn u hu => ?_⟩
        rcases Nat.eq_or_lt_of_le hu with rfl | hu
        · exact (hk n (by omega)).trans (hk (n+1) (by omega)).symm
        exact hl n (by omega) u (by omega)
    obtain ⟨k,hk⟩ := h
    refine ⟨k+1,fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i =>
      by_contra! le
      have := step_pos hw (Nat.zero_lt_succ i)
      have e := hk (i+1) (by omega) (step w (i+1)).toNat (by omega)
      rw [Int.toNat_of_nonneg this.le] at e
      exact (birth w i).ne e
  intro ha u
  obtain ⟨k,hk⟩ := ha u
  refine (finite_iff_constant w u).mpr ⟨k+1,fun n hn => ?_⟩
  exact stable hw (Nat.zero_lt_succ k) (fun j hj => hk j (by omega)) le_rfl hn

end A403329Cofinite
