import A403329CofiniteCore
import A403329CofiniteLift

namespace A403329Cofinite.C
open A403329 Finset

variable {w : Weight} {k : ℕ}

theorem raw_map (w : Weight) (x : Row) :
    raw w (x.map Nat.cast) = ∑ i ∈ range x.length, (idx x i : ℤ) * w (x.length-1-i) := by
  induction x with
  | nil => simp [raw]
  | cons a xs ih =>
    rw [List.map_cons, raw, List.length_map, ih, List.length_cons, sum_range_succ', add_comm]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, show idx (a::xs) 0 = a by rfl]
    congr 1
    exact sum_congr rfl fun i _ => by
      rw [show idx (a::xs) (i+1) = idx xs i by rfl, show xs.length-(i+1) = xs.length-1-i by omega]

theorem loss_score (w : Weight) {x : Row} (hx : IsPerm k x) :
    loss w (x.map Nat.cast) = score w k x := by
  have hr : run 0 k = (List.range k).map Nat.cast := by simp [run]
  rw [loss, List.length_map, hx.len, hr, raw_map, raw_map, hx.len, List.length_range,
    ← sum_sub_distrib, score]
  refine sum_congr rfl fun i hi => ?_
  have h : i < (List.range k).length := by simpa using mem_range.mp hi
  rw [idx_get h, List.getElem_range, offset, sub_mul]

theorem to_score (hk : 5 ≤ k) {d : ℤ} (hit : Hits w k standard d) :
    ∃ x, IsPerm k x ∧ score w k x = d := by
  obtain ⟨xs,hp,he⟩ := hit
  rw [labels_standard k hk] at hp
  have hmap : (xs.map Int.toNat).map Nat.cast = xs := by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hy)
    simp
  have perm : IsPerm k (xs.map Int.toNat) := by
    simpa [IsPerm,run,List.map_map,Function.comp_def] using hp.map Int.toNat
  exact ⟨_,perm,by rwa [← loss_score w perm, hmap]⟩

theorem strict (hw : Initial w) (ht : Tail w) : StrictMono w := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases h : i < 7
  · rw [hw i (by omega), hw _ (by omega), pow_succ]
    have : (0:ℤ) < 2^i := by positivity
    omega
  have := weight_bound hw ht (show 7 ≤ i by omega)
  have := (ht i (by omega)).1
  omega

theorem steps (hw : Initial w) (ht : Tail w) (i : ℕ) (hi : 4 ≤ i) : 8 ≤ step w i := by
  unfold step
  by_cases h : i ≤ 7
  · rw [hw _ (by omega), hw _ (by omega)]
    interval_cases i <;> decide
  have h' := ht (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h'
  have := weight_bound hw ht (show 7 ≤ i-1 by omega)
  omega

def four (x : Row) : ℤ :=
  (idx x 0:ℤ) * 8 + ((idx x 1:ℤ)-1) * 4 + ((idx x 2:ℤ)-2)*2 + ((idx x 3:ℤ)-3)

theorem four_eq (hw : Initial w) (x : Row) : score w 4 x = four x := by
  norm_num [score, sum_range_succ, offset, four, hw 0 (by decide), hw 1 (by decide),
    hw 2 (by decide), hw 3 (by decide)]

theorem four_small (hw : Initial w) (d : ℕ) (hd : d < 8) :
    0 < mass w 4 d ↔ d ≠ 3 ∧ d ≠ 7 := by
  have he : ((List.range 4).permutations'.any fun x => four x == (d:ℤ)) = true ↔
      d ≠ 3 ∧ d ≠ 7 := by
    interval_cases d <;> decide +kernel
  rw [mass_pos, ← he, List.any_eq_true]
  simp only [List.mem_permutations', IsPerm, four_eq hw, beq_iff_eq]

theorem small (hw : Initial w) (ht : Tail w) (d : ℕ) (hd : d < 8) :
    Present w d ↔ d ≠ 3 ∧ d ≠ 7 := by
  rw [← four_small hw d hd]
  constructor
  · rintro ⟨n,_,h⟩
    have hm := mass_pos.mpr h
    have he := stable (strict hw ht) (by decide : 0 < 4)
      (fun j hj => show (7:ℤ) < step w j from steps hw ht j hj)
      (show (d:ℤ) ≤ 7 by omega) (le_max_left 4 n)
    rw [← he]
    exact hm.trans_le (mass_mono w d (le_max_right 4 n))
  exact fun h => ⟨4,by decide,mass_pos.mp h⟩

theorem translate_present (w : Weight) (c d : ℤ) :
    Present (fun i => w i + c) d ↔ Present w d := by
  constructor <;> rintro ⟨n,hn,x,hx,h⟩ <;> refine ⟨n,hn,x,hx,?_⟩
  · rwa [translate w c hx] at h
  rwa [translate w c hx]

end A403329Cofinite.C
