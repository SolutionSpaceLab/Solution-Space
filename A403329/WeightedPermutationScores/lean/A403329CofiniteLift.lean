import A403329CofiniteWords

/-! Each stored path gives the index of an edge/child interval and
an integral right endpoint. Consecutive twentieth-bands may share a path
when the exact endpoint inequalities hold on the entire wider band. -/
namespace A403329Cofinite.C

abbrev Options := List (ℤ × Cell)
abbrev Path := List (ℕ × ℤ)
abbrev Plan := List (ℤ × Path)

def Available (tab : Table) (s : State) (opts : Options) :=
  ∀ e ∈ opts, ∃ t cs, Edge s e.1 t ∧ tab t cs ∧ e.2 ∈ cs

theorem stop (tab : Table) (s : State) : Available tab s [] := by simp [Available]

theorem addEdge {tab : Table} {s t : State} {cs : List Cell} {opts : Options}
    (a : ℤ) (row : tab t cs) (len : t.length = 5)
    (test : (a :: t.map (· + 1)).isPerm (s ++ [5]) = true)
    (tail : Available tab s opts) :
    Available tab s (cs.map (fun c => (a,c)) ++ opts) := by
  intro e he
  rcases List.mem_append.mp he with hm|hr
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact ⟨t,cs,⟨len,List.isPerm_iff.mp test⟩,row,hc⟩
  exact tail e hr

/-- Cross products in (30), with both signs allowed. -/
def fits (e : ℤ × Cell) (p q x y : ℤ) : Bool :=
  let a := e.1 * 32
  decide (20*e.2.1 ≤ p*(x-a)) && decide (20*e.2.1 ≤ q*(x-a)) &&
  decide (p*(y-a) ≤ 20*e.2.2) && decide (q*(y-a) ≤ 20*e.2.2)

def walk (opts : Options) (p q : ℤ) : ℤ → ℤ → Path → Bool
  | x, y, [] => decide (y ≤ x)
  | x, y, (i,z) :: more =>
    match opts[i]? with
    | none => false
    | some e => fits e p q x z && walk opts p q z y more

def sweep (opts : Options) (c : Cell) : ℤ → Plan → Bool
  | p, [] => decide (44 ≤ p)
  | p, (q,path) :: more =>
    decide (p < q) && walk opts p q c.1 c.2 path && sweep opts c q more

def verify (opts : Options) : List Cell → List Plan → Bool
  | [], [] => true
  | c :: cs, pl :: rest => sweep opts c 30 pl && verify opts cs rest
  | _, _ => false

variable {x y u v z p q : ℤ} {opts : Options} {e : ℤ × Cell} {c : Cell}

def Reaches (opts : Options) (u v z : ℤ) :=
  ∃ e ∈ opts, Inside e.2 (z - e.1*32*v) u

theorem fits_sound (hu : 0 < u) (lo : p*u ≤ 20*v) (hi : 20*v ≤ q*u)
    (hf : fits e p q x y = true) (hx : x*v ≤ z) (hy : z ≤ y*v) :
    Inside e.2 (z - e.1*32*v) u := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨a,b⟩,d⟩,f⟩ := hf
  constructor
  · rcases le_total 0 (x - e.1*32) with h|h
    · linarith only [hx, mul_le_mul_of_nonneg_right a hu.le, mul_le_mul_of_nonneg_right lo h]
    · linarith only [hx, mul_le_mul_of_nonneg_right b hu.le, mul_le_mul_of_nonpos_right hi h]
  · rcases le_total 0 (y - e.1*32) with h|h
    · linarith only [hy, mul_le_mul_of_nonneg_right f hu.le, mul_le_mul_of_nonneg_right hi h]
    · linarith only [hy, mul_le_mul_of_nonneg_right d hu.le, mul_le_mul_of_nonpos_right lo h]

theorem walk_sound (hu : 0 < u) (hv : 0 < v) (lo : p*u ≤ 20*v) (hi : 20*v ≤ q*u)
    {path : Path} (h : walk opts p q x y path = true) (hx : x*v ≤ z) (hy : z ≤ y*v)
    (hne : path ≠ []) : Reaches opts u v z := by
  induction path generalizing x with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨i,m⟩ := pair
    rw [walk] at h
    cases he : opts[i]? with
    | none => simp [he] at h
    | some e =>
      simp only [he, Bool.and_eq_true] at h
      rcases le_or_gt z (m*v) with hm|hm
      · exact ⟨e,List.mem_of_getElem? he,fits_sound hu lo hi h.1 hx hm⟩
      have hn : rest ≠ [] := by
        intro hn
        rw [hn, walk, decide_eq_true_eq] at h
        exact (not_le.mpr hm) (hy.trans (mul_le_mul_of_nonneg_right h.2 hv.le))
      exact ih h.2 hm.le hn

theorem sweep_sound (hu : 0 < u) (hv : 0 < v) (hi : 20*v ≤ 44*u)
    (hc : Inside c z v) (len : c.1 < c.2) {pl : Plan}
    (h : sweep opts c p pl = true) (lo : p*u ≤ 20*v) (hp : p < 44) :
    Reaches opts u v z := by
  induction pl generalizing p with
  | nil => simp [sweep] at h; omega
  | cons pair rest ih =>
    obtain ⟨q,path⟩ := pair
    simp only [sweep, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases le_or_gt (20*v) (q*u) with hq|hq
    · apply walk_sound hu hv lo hq h.1.2 hc.1 hc.2
      intro hn
      have hh := h.1.2
      rw [hn, walk, decide_eq_true_eq] at hh
      omega
    apply ih h.2 hq.le
    by_contra! h'
    exact (not_le.mpr hq) (hi.trans (mul_le_mul_of_nonneg_right h' hu.le))

theorem verify_sound {cs : List Cell} {plans : List Plan} (hu : 0 < u) (hv : 0 < v)
    (lo : 30*u ≤ 20*v) (hi : 20*v ≤ 44*u) (h : verify opts cs plans = true)
    (lens : cs.all (fun c => decide (c.1 < c.2)) = true) (hm : c ∈ cs) (hc : Inside c z v) :
    Reaches opts u v z := by
  induction cs generalizing plans with
  | nil => simp at hm
  | cons cell cs ih =>
    cases plans with
    | nil => simp [verify] at h
    | cons pl pls =>
      simp only [verify, Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at lens
      rcases List.mem_cons.mp hm with rfl|hm
      · exact sweep_sound hu hv hi hc lens.1 h.1 lo (by decide)
      exact ih h.2 lens.2 hm

def Closed (tab : Table) (s : State) (cs : List Cell) :=
  ∀ u v z : ℤ, 0 < u → 0 < v → 30*u ≤ 20*v → 20*v ≤ 44*u →
    ∀ c ∈ cs, Inside c z v →
      ∃ a t qs cell, Edge s a t ∧ tab t qs ∧ cell ∈ qs ∧ Inside cell (z - a*32*v) u

theorem closeRow {tab : Table} {s : State} {cs : List Cell}
    (av : Available tab s opts) (plans : List Plan) (h : verify opts cs plans = true)
    (lens : cs.all (fun c => decide (c.1 < c.2)) = true) : Closed tab s cs := by
  intro u v z hu hv lo hi c hm hc
  obtain ⟨⟨a,cell⟩,he,hp⟩ := verify_sound hu hv lo hi h lens hm hc
  obtain ⟨t,qs,edge,row,hmem⟩ := av _ he
  exact ⟨a,t,qs,cell,edge,row,hmem,hp⟩

variable {w : Weights} {tab : Table} {k : ℕ}

theorem weight_bound (hw : Initial w) (ht : Tail w) (hi : 7 ≤ k) :
    128 + ((k : ℤ)-7) ≤ w k := by
  induction k, hi using Nat.le_induction with
  | base => rw [hw 7 (by decide)]; decide
  | succ n hn ih => have := (ht n hn).1; omega

theorem propagate (hw : Initial w) (ht : Tail w) (ini : Valid tab w 8)
    (step : ∀ s cs, tab s cs → Closed tab s cs) (hk : 8 ≤ k) : Valid tab w k := by
  induction k, hk using Nat.le_induction with
  | base => exact ini
  | succ n hn ih =>
    intro s cs row c hc d hd
    have h := weight_bound hw ht (by omega : 7 ≤ n-1)
    have h' := ht (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h'
    rw [Nat.add_sub_cancel] at hd
    obtain ⟨a,t,qs,cell,ed,r,hm,he⟩ := step s cs row (w (n-1)) (w n) _
      (by omega) (by omega) (by omega) (by omega) c hc hd
    rw [show 32*(d-8)-a*32*w n = 32*(d-a*w n-8) by ring] at he
    exact prepend hn ed (ih t qs r cell hm _ he)

end A403329Cofinite.C
