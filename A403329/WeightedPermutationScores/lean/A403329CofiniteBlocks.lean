import A403329CofiniteArithmetic

namespace A403329Cofinite.Blocks
open A403329 Finset
variable {w : Weight} {n m : ℕ} {x y : Row} {d e : ℤ}

def AtLength (w : Weight) (n : ℕ) (d : ℤ) := ∃ x, IsPerm n x ∧ score w n x = d
def Full (w : Weight) (n : ℕ) (h : ℤ) := ∀ d : ℤ, 0 ≤ d → d < h → AtLength w n d
def unitW : Weight := fun i => i
def rev (n : ℕ) := (List.range n).reverse
def mirror (n : ℕ) (x : Row) := x.map (fun i => n-1-i)
def top (w : Weight) (n : ℕ) := score w n (rev n)
def f (n : ℕ) := top unitW n

theorem grow (h : AtLength w n d) (hn : n ≤ m) : AtLength w m d := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨_,hx.pad r,embed w hx r⟩

theorem combine (h : AtLength w n d) (g : AtLength (fun i => w (n+i)) m e) :
    AtLength w (n+m) (d+e) := by
  obtain ⟨x,hx,rfl⟩ := h
  obtain ⟨y,hy,rfl⟩ := g
  let z := y ++ x.map (m+·)
  have hz : IsPerm (m+n) z := by
    rw [IsPerm,List.range_add]
    exact List.Perm.append hy (List.Perm.map _ hx)
  rw [Nat.add_comm n m, add_comm (score w n x)]
  refine ⟨z,hz,?_⟩
  rw [score, sum_range_add, score, score]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hl : i < y.length := by rwa [hy.len]
    have he : idx z i = idx y i := by rw [idx, show z = _ from rfl, List.getElem?_append_left hl]; rfl
    rw [offset, he, offset, show m+n-1-i = n+(m-1-i) by omega]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  have hi' : i < x.length := by rwa [hx.len]
  have he : idx z (m+i) = m + idx x i := by
    simp [idx,z,List.getElem?_append_right (show y.length ≤ m+i by rw [hy.len];omega),
      hy.len,List.getElem?_eq_getElem hi']
  rw [offset,he,offset,show m+n-1-(m+i) = n-1-i by omega]
  push_cast
  ring

theorem rev_perm (n : ℕ) : IsPerm n (rev n) := List.reverse_perm _

theorem idx_rev (hi : m < n) : idx (rev n) m = n-1-m := by
  rw [idx_get (by rw [(rev_perm n).len]; exact hi)]
  simp [rev,List.getElem_reverse]

theorem mirror_perm (h : IsPerm n x) : IsPerm n (mirror n x) := by
  have ht : mirror n (List.range n) = rev n := by
    refine List.ext_getElem (by simp [mirror,rev]) ?_
    intro i hi hi'
    simp [mirror,rev,List.getElem_reverse]
  exact (List.Perm.map (fun i => n-1-i) h).trans (ht.symm ▸ rev_perm n : IsPerm n (mirror n (List.range n)))

theorem reflect (w : Weight) (h : IsPerm n x) :
    score w n (mirror n x) + score w n x = top w n := by
  rw [top, score, score, score, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have hl : i < (mirror n x).length := by rwa [(mirror_perm h).len]
  have he : idx (mirror n x) i = n-1-idx x i := by
    rw [idx_get hl, idx_get (by rwa [h.len] : i < x.length)]
    simp [mirror]
  rw [← add_mul, offset, offset, offset, he, idx_rev hi']
  congr 1
  have := h.lt hi'
  omega

theorem maximum (hw : StrictMono w) (h : IsPerm n x) : score w n x ≤ top w n := by
  rw [← reflect w h]
  exact le_add_of_nonneg_left (nonneg hw (mirror_perm h))

theorem top_formula (w : Weight) (n : ℕ) :
    top w (n+1) = ∑ i ∈ range n, ((i:ℤ)+1)*((n:ℤ)-i)*step w (n-i) := by
  rw [top,parts w (rev_perm _)]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  have he : ∀ t ≤ n+1, (∑ j ∈ range t, offset (rev (n+1)) j) =
      (t:ℤ)*((n:ℤ)+1-t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,ih (by omega),offset,idx_rev (by omega)]
      push_cast
      rw [show ((↑(n-t)):ℤ) = n-t by omega]
      ring
  rw [partialSum,he _ (by omega)]
  push_cast
  ring

theorem f_sum (n : ℕ) :
    f n = ∑ i ∈ range n, (2*(i:ℤ) - ((n:ℤ)-1))*i := by
  rw [f, top, score, ← sum_range_reflect _ n]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [offset, idx_rev (by omega), unitW, show n-1-(n-1-i) = i by omega,
    show (↑(n-1-i):ℤ) = (n:ℤ)-1-i by omega]
  ring

theorem cubic (n : ℕ) : 6*f n = (n:ℤ)^3 - n := by
  have ht : ∀ k : ℕ, 2*(∑ i ∈ range k, (i:ℤ)) = k*((k:ℤ)-1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ]; push_cast; linarith
  induction n with
  | zero => simp [f_sum]
  | succ n ih =>
    rw [f_sum] at ih ⊢
    rw [sum_range_succ]
    push_cast
    have he (i : ℕ) : (2*(i:ℤ)-((n:ℤ)+1-1))*i = (2*(i:ℤ)-((n:ℤ)-1))*i - i := by ring
    simp_rw [he,sum_sub_distrib]
    linarith [ht n]

theorem f_double (hn : 4 ≤ n) : f (n+1) ≤ 2*f n := by
  have h : 0 ≤ (n:ℤ)*((n:ℤ)+1)*((n:ℤ)-4) :=
    mul_nonneg (by positivity) (by omega)
  have h' := cubic (n+1)
  push_cast at h'
  linarith only [h,h',cubic n]

theorem unit_four {d : ℤ} (hd : 0 ≤ d) (hu : d ≤ f 4) : AtLength unitW 4 d := by
  have hf : f 4 = 10 := by have he := cubic 4; norm_num at he; omega
  rw [hf] at hu
  have h : ((List.range 4).permutations'.any fun x =>
      ((idx x 0 : ℤ)*3 + ((idx x 1 : ℤ)-1)*2 + ((idx x 2 : ℤ)-2)) == d) = true := by
    interval_cases d <;> decide +kernel
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
  refine ⟨x,List.mem_permutations'.mp hx,?_⟩
  norm_num [score, sum_range_succ, unitW, offset]
  exact beq_iff_eq.mp he

theorem unit_full (hn : 4 ≤ n) (hd : 0 ≤ d) (hu : d ≤ f n) : AtLength unitW n d := by
  induction n, hn using Nat.le_induction generalizing d with
  | base => exact unit_four hd hu
  | succ n hn ih =>
    by_cases h : d ≤ f n
    · exact grow (ih hd h) (by omega)
    have h2 := f_double hn
    obtain ⟨x,hx,he⟩ := ih (d := f (n+1)-d) (by omega) (by omega)
    obtain ⟨y,hy,hy'⟩ := grow (show AtLength unitW n (f (n+1)-d) from ⟨x,hx,he⟩)
      (show n ≤ n+1 by omega)
    exact ⟨_,mirror_perm hy,by have ha := reflect unitW hy; unfold f at *; omega⟩

theorem block {a c : ℤ} (hn : 4 ≤ n)
    (linear : ∀ i, i < n → w i = a*i + c) (hd : 0 ≤ d) (hu : d ≤ f n) :
    AtLength w n (a*d) := by
  obtain ⟨x,hx,rfl⟩ := unit_full hn hd hu
  refine ⟨x,hx,?_⟩
  rw [← affine unitW a c hx, score, score]
  exact sum_congr rfl fun i hi => by
    rw [linear _ (by have := mem_range.mp hi; omega)]
    rfl

theorem step_bound (hw : StrictMono w) {a : ℤ}
    (ha : ∀ i, 0 < i → i < n → step w i ≤ a) (hx : IsPerm n x) :
    score w n x ≤ a * f n := by
  apply (maximum hw hx).trans
  cases n with
  | zero => simp [f,top,score]
  | succ n =>
    rw [f,top_formula,top_formula,mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := mem_range.mp hi
    have he : step unitW (n-i) = 1 := by simp only [step,unitW]; omega
    rw [he, mul_one, mul_comm a]
    exact mul_le_mul_of_nonneg_left (ha _ (by omega) (by omega))
      (mul_nonneg (by positivity) (by omega))

theorem permanent_gap (hw : StrictMono w) (hn : 0 < n)
    (hd : top w n < d) (ht : ∀ j, n ≤ j → d < step w j) : ¬ Present w d := by
  rintro ⟨k,_,hk⟩
  have h := (mass_pos.mpr hk).trans_le (mass_mono w d (le_max_left k n))
  change 0 < mass w (max k n) d at h
  rw [stable hw hn ht le_rfl (le_max_right _ _)] at h
  obtain ⟨x,hx,rfl⟩ := mass_pos.mp h
  exact (not_le.mpr hd) (maximum hw hx)

end A403329Cofinite.Blocks
