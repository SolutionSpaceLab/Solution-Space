import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# OEIS A403164 — 123-avoiding permutations with increasing cycles

Conjecture of Ayman Sulaiman Al Adawi, OEIS A403164, revision 23.
https://oeis.org/A403164
Proof and Lean formalization developed with OpenAI GPT assistance.

Lean 4.19.0 · Mathlib v4.19.0
Run in a matching Mathlib project with
    lake env lean -DwarningAsError=true A403164.lean

核验入口
* a403164 直接计算 Fin n 上避免 123 且各循环从最小元起按映射方向严格递增的排列数。
  Fin n 用 0 至 n−1 编号。平移标签保持大小关系和循环方向。
* A403164 给出 ℚ⟦X⟧ 中清除分母后的等式。令 D(0)=1 且 D²=1−4X²，结论为
  2X(1−X)² D ∑ a(n)Xⁿ = 1+3X−2X²−7X³−(1+X+2X²−3X³)D。
* A403164_formula 在分式域中直接给出 OEIS 所列的分式，保留 2X(1−X)² 分母。
* sqrt_exists_unique 证明该分支存在且唯一。A403164_iff 证明等式唯一确定全部系数。
* 证明按最小元所在的循环递推，三循环部分用区间分块和容斥计数。
  末尾的 #print axioms 可检查上述定理依赖的公理。
-/

open Finset Function
open scoped Classical
noncomputable section
namespace Increasing123

set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
set_option grind.warning false

/-! ## Finite graphs and deletions

We work on arbitrary finite subsets of ℕ so that deleting a cycle keeps all
remaining labels intact. A plot is the relation "the image of i is j".
Cover packages the bijection laws and the reduced cycle condition. The next
section proves that this reduction is exact under 123 avoidance.
-/

section
abbrev Labels := Finset ℕ
abbrev Plot := ℕ → ℕ → Prop

def join (p q : Plot) : Plot := fun i j => p i j ∨ q i j
def EdgeSub (p q : Plot) : Prop := ∀ ⦃i j⦄, p i j → q i j

def Oriented (i j k : ℕ) :=
  i < j ∧ j < k ∨ j < k ∧ k < i ∨ k < i ∧ i < j

/-- Graph of a permutation. The last clause spells out fixed points,
transpositions and forward 3-cycles, allowing all rotations. -/
structure Cover (s : Labels) (p : Plot) : Prop where
  left : ∀ ⦃i j⦄, p i j → i ∈ s
  right : ∀ ⦃i j⦄, p i j → j ∈ s
  out : ∀ ⦃i⦄, i ∈ s → ∃ j, p i j
  src : ∀ ⦃i j k⦄, p i j → p i k → j = k
  tgt : ∀ ⦃i j k⦄, p i k → p j k → i = j
  cyc : ∀ ⦃i j⦄, p i j → i = j ∨ p j i ∨ ∃ k, p j k ∧ p k i ∧ Oriented i j k

def Avoid (p : Plot) : Prop :=
  ∀ ⦃i j k u v w⦄, p i u → p j v → p k w → i < j → j < k → u < v → v < w → False

def Down (p : Plot) : Prop :=
  ∀ ⦃i j u v⦄, p i u → p j v → i < j → u < v → False

variable {s t : Labels} {p q : Plot} {a b c : ℕ}

theorem Cover.inc (h : Cover s p) (ha : a ∈ s) : ∃ j, p j a := by
  obtain ⟨j,hj⟩ := h.out ha
  rcases h.cyc hj with rfl | h' | ⟨k,_,hk,_⟩
  · exact ⟨_,hj⟩
  · exact ⟨_,h'⟩
  · exact ⟨_,hk⟩

theorem Cover.joined (h : Cover s p) (k : Cover t q) (d : Disjoint s t) :
    Cover (s ∪ t) (join p q) := by
  rw [disjoint_left] at d
  constructor
  · rintro i j (e|e)
    · exact mem_union_left _ (h.left e)
    · exact mem_union_right _ (k.left e)
  · rintro i j (e|e)
    · exact mem_union_left _ (h.right e)
    · exact mem_union_right _ (k.right e)
  · intro i hi
    rcases mem_union.mp hi with e|e
    · obtain ⟨j,hj⟩ := h.out e
      exact ⟨_, Or.inl hj⟩
    · obtain ⟨j,hj⟩ := k.out e
      exact ⟨_, Or.inr hj⟩
  · rintro i j l (e|e) (f|f)
    · exact h.src e f
    · exact (d (h.left e) (k.left f)).elim
    · exact (d (h.left f) (k.left e)).elim
    · exact k.src e f
  · rintro i j l (e|e) (f|f)
    · exact h.tgt e f
    · exact (d (h.right e) (k.right f)).elim
    · exact (d (h.right f) (k.right e)).elim
    · exact k.tgt e f
  · rintro i j (e|e)
    · rcases h.cyc e with f|f|⟨l,f,g,w⟩
      · exact .inl f
      · exact .inr (.inl (.inl f))
      · exact .inr (.inr ⟨l,.inl f,.inl g,w⟩)
    · rcases k.cyc e with f|f|⟨l,f,g,w⟩
      · exact .inl f
      · exact .inr (.inl (.inr f))
      · exact .inr (.inr ⟨l,.inr f,.inr g,w⟩)

theorem Cover.cut (h : Cover s p) (t : Labels)
    (cl : ∀ ⦃i j⦄, p i j → (i ∈ t ↔ j ∈ t)) (sub : t ⊆ s) :
    Cover t (fun i j => i ∈ t ∧ p i j) := by
  refine ⟨fun _ _ e => e.1, fun _ _ e => (cl e.2).mp e.1, ?_,
    fun _ _ _ e f => h.src e.2 f.2, fun _ _ _ e f => h.tgt e.2 f.2, ?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := h.out (sub hi)
    exact ⟨j,hi,hj⟩
  · rintro i j ⟨hi,hj⟩
    have he := (cl hj).mp hi
    rcases h.cyc hj with r|r|⟨k,f,g,w⟩
    · exact .inl r
    · exact .inr (.inl ⟨he,r⟩)
    · exact .inr (.inr ⟨k,⟨he,f⟩,⟨(cl f).mp he,g⟩,w⟩)

theorem Cover.remove (h : Cover s p) (k : Cover t q) (sub : EdgeSub q p) :
    ∃ r, Cover (s \ t) r ∧ p = join q r := by
  have cl : ∀ ⦃i j⦄, p i j → (i ∈ t ↔ j ∈ t) := by
    intro i j e
    constructor
    · intro hi
      obtain ⟨l,hl⟩ := k.out hi
      rw [h.src e (sub hl)]
      exact k.right hl
    · intro hj
      obtain ⟨l,hl⟩ := k.inc hj
      rw [h.tgt e (sub hl)]
      exact k.left hl
  refine ⟨_,h.cut (s \ t) ?_ sdiff_subset,?_⟩
  · intro i j e
    simp [h.left e,h.right e,cl e]
  · funext i j
    apply propext
    constructor
    · intro e
      by_cases hi : i ∈ t
      · obtain ⟨l,hl⟩ := k.out hi
        exact .inl (h.src (sub hl) e ▸ hl)
      · exact .inr ⟨mem_sdiff.mpr ⟨h.left e,hi⟩,e⟩
    · rintro (e|e)
      · exact sub e
      · exact e.2

def single (a : ℕ) : Plot := fun i j => i = a ∧ j = a
def swapP (a b : ℕ) : Plot := fun i j => i = a ∧ j = b ∨ i = b ∧ j = a
def tri (a b c : ℕ) : Plot := fun i j =>
  i = a ∧ j = b ∨ i = b ∧ j = c ∨ i = c ∧ j = a

theorem single_ok (a : ℕ) : Cover {a} (single a) := by
  constructor <;> simp [single] <;> grind

theorem swap_ok (a b : ℕ) : Cover {a,b} (swapP a b) := by
  constructor <;> simp [swapP] <;> grind

theorem tri_ok (h : a < b) (k : b < c) : Cover {a,b,c} (tri a b c) := by
  constructor
  rotate_left 5
  · rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨c,by simp [tri],by simp [tri],.inl ⟨h,k⟩⟩)
    · exact .inr (.inr ⟨a,by simp [tri],by simp [tri],.inr (.inr ⟨h,k⟩)⟩)
    · exact .inr (.inr ⟨b,by simp [tri],by simp [tri],.inr (.inl ⟨h,k⟩)⟩)
  all_goals simp [tri] <;> grind

theorem Cover.first (h : Cover s p) (ha : a ∈ s) (lo : ∀ i ∈ s, a ≤ i) :
    p a a ∨ (∃ b, a < b ∧ EdgeSub (swapP a b) p) ∨
      ∃ b c, a < b ∧ b < c ∧ EdgeSub (tri a b c) p := by
  obtain ⟨b,hb⟩ := h.out ha
  have hab := lo b (h.right hb)
  rcases h.cyc hb with rfl | f | ⟨c,f,g,w⟩
  · exact .inl hb
  · by_cases he : a = b
    · exact .inl (he ▸ hb)
    exact .inr (.inl ⟨b,by omega,by unfold EdgeSub swapP; grind⟩)
  · have := lo c (h.right f)
    unfold Oriented at w
    exact .inr (.inr ⟨b,c,by omega,by omega,by unfold EdgeSub tri; grind⟩)

end

/-! ## The original class of permutations

InCycle allows arbitrary lengths. All steps except the return must increase.
Three consecutive rising edges give a 123, so only lengths 1, 2 and 3
survive. The graph map is injective and every cover is a permutation graph.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

/-- A cycle of length m+1, written from its minimum in the direction of
the edges. The final disjunction marks one edge on this cycle. -/
def InCycle (p : Plot) (i j : ℕ) : Prop :=
  ∃ (m : ℕ) (v : ℕ → ℕ),
    (∀ k < m, v k < v (k+1) ∧ p (v k) (v (k+1))) ∧
    p (v m) (v 0) ∧
    ((i = v m ∧ j = v 0) ∨ ∃ k < m, i = v k ∧ j = v (k+1))

def Forward (p : Plot) := ∀ ⦃i j⦄, p i j → InCycle p i j

theorem cycle_length (h : Avoid p) {m : ℕ} {v : ℕ → ℕ}
    (step : ∀ k < m, v k < v (k+1) ∧ p (v k) (v (k+1))) : m ≤ 2 := by
  by_contra! hm
  obtain ⟨ab,e⟩ := step 0 (by omega)
  obtain ⟨bc,f⟩ := step 1 (by omega)
  obtain ⟨cd,g⟩ := step 2 (by omega)
  exact h e f g ab bc bc cd

theorem short (h : Avoid p) (hf : Forward p) (e : p a b) :
    a = b ∨ p b a ∨ ∃ k, p b k ∧ p k a ∧ Oriented a b k := by
  obtain ⟨m,v,hv,ret,mark⟩ := hf e
  have hm := cycle_length h hv
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl|rfl|rfl
  · rcases mark with ⟨rfl,rfl⟩|⟨k,hk,_⟩
    · exact .inl rfl
    · omega
  · obtain ⟨_,g⟩ := hv 0 (by decide)
    rcases mark with ⟨rfl,rfl⟩|⟨k,hk,rfl,rfl⟩
    · exact .inr (.inl g)
    · have : k = 0 := by omega
      subst k
      exact .inr (.inl ret)
  · obtain ⟨h1,g⟩ := hv 0 (by decide)
    obtain ⟨h2,f⟩ := hv 1 (by decide)
    rcases mark with ⟨rfl,rfl⟩|⟨k,hk,rfl,rfl⟩
    · exact .inr (.inr ⟨v 1,g,f,.inr (.inl ⟨h1,h2⟩)⟩)
    · rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
      · exact .inr (.inr ⟨v 2,f,ret,.inl ⟨h1,h2⟩⟩)
      · exact .inr (.inr ⟨v 0,ret,g,.inr (.inr ⟨h1,h2⟩)⟩)

theorem forward_two (ab : a < b) (u : p a b) (v : p b a) :
    InCycle p a b ∧ InCycle p b a := by
  let z := fun i : ℕ => if i = 0 then a else b
  have step : ∀ k < 1, z k < z (k+1) ∧ p (z k) (z (k+1)) := by
    intro k hk
    have : k = 0 := by omega
    subst k; exact ⟨ab,u⟩
  exact ⟨⟨1,z,step,v,.inr ⟨0,by decide,rfl,rfl⟩⟩,⟨1,z,step,v,.inl ⟨rfl,rfl⟩⟩⟩

theorem forward_three (ab : a < b) (bc : b < c) (u : p a b) (v : p b c) (w : p c a) :
    InCycle p a b ∧ InCycle p b c ∧ InCycle p c a := by
  let z := fun i : ℕ => if i = 0 then a else if i = 1 then b else c
  have step : ∀ k < 2, z k < z (k+1) ∧ p (z k) (z (k+1)) := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · exact ⟨ab,u⟩
    · exact ⟨bc,v⟩
  exact ⟨⟨2,z,step,w,.inr ⟨0,by decide,rfl,rfl⟩⟩,
    ⟨2,z,step,w,.inr ⟨1,by decide,rfl,rfl⟩⟩,⟨2,z,step,w,.inl ⟨rfl,rfl⟩⟩⟩

theorem Cover.forward (hp : Cover s p) : Forward p := by
  intro i j e
  by_cases eq : i = j
  · subst j
    exact ⟨0,fun _ => i,by simp,e,.inl ⟨rfl,rfl⟩⟩
  rcases hp.cyc e with h|f|⟨k,f,g,h⟩
  · exact (eq h).elim
  · rcases lt_or_gt_of_ne eq with h|h
    · exact (forward_two h e f).1
    · exact (forward_two h f e).2
  rcases h with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · exact (forward_three h k e f g).1
  · exact (forward_three h k f g e).2.2
  · exact (forward_three h k g e f).2.1

variable {n : ℕ}

def graph (σ : Equiv.Perm (Fin n)) : Plot := fun i j =>
  ∃ t : Fin n, t.val = i ∧ (σ t).val = j

def No123 (σ : Equiv.Perm (Fin n)) :=
  ∀ i j k, i < j → j < k → σ i < σ j → σ j < σ k → False

def IncreasingCycles (σ : Equiv.Perm (Fin n)) := Forward (graph σ)

def a403164 (n : ℕ) : ℕ :=
  #(Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => No123 σ ∧ IncreasingCycles σ))

theorem graph_avoid (σ : Equiv.Perm (Fin n)) : Avoid (graph σ) ↔ No123 σ := by
  constructor
  · intro h i j k ij jk u v
    exact h ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ ⟨k,rfl,rfl⟩ ij jk u v
  · rintro h _ _ _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ ⟨k,rfl,rfl⟩
    exact h i j k

theorem graph_cover (σ : Equiv.Perm (Fin n)) (h : No123 σ) (g : IncreasingCycles σ) :
    Cover (range n) (graph σ) := by
  constructor
  · rintro i j ⟨x,rfl,rfl⟩; exact mem_range.mpr x.isLt
  · rintro i j ⟨x,rfl,rfl⟩; exact mem_range.mpr (σ x).isLt
  · intro i hi
    exact ⟨_,⟨⟨i,mem_range.mp hi⟩,rfl,rfl⟩⟩
  · rintro i j k ⟨x,rfl,rfl⟩ ⟨y,h,rfl⟩
    rw [Fin.ext h]
  · rintro i j k ⟨x,rfl,rfl⟩ ⟨y,rfl,h⟩
    rw [σ.injective (Fin.ext h)]
  · exact fun _ _ e => short ((graph_avoid σ).mpr h) g e

theorem graph_inj : Injective (@graph n) := by
  intro σ τ h
  ext i
  have he : graph τ i.val (σ i).val := h ▸ (show graph σ i.val (σ i).val from ⟨i,rfl,rfl⟩)
  obtain ⟨j,eq,he⟩ := he
  rw [Fin.ext eq] at he
  exact he.symm

theorem graph_exists (h : Cover (range n) p) : ∃ σ : Equiv.Perm (Fin n), graph σ = p := by
  have ex : ∀ i : Fin n, ∃ j : Fin n, p i.val j.val := by
    intro i
    obtain ⟨j,hj⟩ := h.out (mem_range.mpr i.isLt)
    exact ⟨⟨j,mem_range.mp (h.right hj)⟩,hj⟩
  let f := fun i => Classical.choose (ex i)
  have ok : ∀ i, p i.val (f i).val := fun i => Classical.choose_spec (ex i)
  have bij : Bijective f := by
    constructor
    · intro i j e
      have := ok i
      rw [e] at this
      exact Fin.ext (h.tgt this (ok j))
    · intro j
      obtain ⟨i,hi⟩ := h.inc (mem_range.mpr j.isLt)
      let v : Fin n := ⟨i,mem_range.mp (h.left hi)⟩
      exact ⟨v,Fin.ext (h.src (ok v) hi)⟩
  refine ⟨Equiv.ofBijective f bij,?_⟩
  funext i j
  apply propext
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ok x
  · intro e
    let x : Fin n := ⟨i,mem_range.mp (h.left e)⟩
    exact ⟨x,rfl,h.src (ok x) e⟩

end

/-! ## Counting on a fixed support

The ambient finite set box s contains the graph of every cover on s.
Prepending a specified cycle is injective. In the decreasing case the
minimum and maximum must be paired, giving exactly one reversal.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

def box (s : Labels) : Finset Plot :=
  ((s ×ˢ s).powerset).image (fun z i j => (i,j) ∈ z)

theorem in_box (h : Cover s p) : p ∈ box s := by
  refine mem_image.mpr ⟨(s ×ˢ s).filter (fun z => p z.1 z.2),
    mem_powerset.mpr (filter_subset _ _),?_⟩
  funext i j
  apply propext
  simp only [mem_filter,mem_product]
  exact ⟨fun e => e.2, fun e => ⟨⟨h.left e,h.right e⟩,e⟩⟩

def fam (s : Labels) (P : Plot → Prop) := (box s).filter fun p => Cover s p ∧ P p

@[simp] theorem mem_fam {P : Plot → Prop} : p ∈ fam s P ↔ Cover s p ∧ P p :=
  ⟨fun e => (mem_filter.mp e).2, fun e => mem_filter.mpr ⟨in_box e.1,e⟩⟩

theorem restrict_join (d : Disjoint s t) (h : Cover s p) (k : Cover t q) :
    (fun i j => i ∈ t ∧ join p q i j) = q := by
  funext i j
  apply propext
  refine ⟨?_,fun e => ⟨k.left e,.inr e⟩⟩
  rintro ⟨hi,e|e⟩
  · exact (disjoint_left.mp d (h.left e) hi).elim
  · exact e

theorem prepend {P Q : Plot → Prop} (d : Disjoint s t) (h : Cover s p)
    (test : ∀ q, Cover t q → (Q (join p q) ↔ P q)) :
    fam (s ∪ t) (fun r => EdgeSub p r ∧ Q r) = (fam t P).image (join p) := by
  ext r
  simp only [mem_fam,mem_image]
  constructor
  · rintro ⟨hr,he,hQ⟩
    obtain ⟨q,hq,rfl⟩ := hr.remove h he
    rw [union_sdiff_cancel_left d] at hq
    exact ⟨q,⟨hq,(test q hq).mp hQ⟩,rfl⟩
  · rintro ⟨q,⟨hq,hP⟩,rfl⟩
    exact ⟨h.joined hq d, fun _ _ e => .inl e, (test q hq).mpr hP⟩

theorem join_inj {P : Plot → Prop} (d : Disjoint s t) (h : Cover s p) :
    Set.InjOn (join p) ↑(fam t P) := by
  intro q hq r hr e
  have eq := congrArg (fun f : Plot => fun i j => i ∈ t ∧ f i j) e
  exact (restrict_join d h (mem_fam.mp hq).1).symm.trans
    (eq.trans (restrict_join d h (mem_fam.mp hr).1))

theorem peel_card {P Q : Plot → Prop} (d : Disjoint s t) (h : Cover s p)
    (test : ∀ q, Cover t q → (Q (join p q) ↔ P q)) :
    #(fam (s ∪ t) (fun r => EdgeSub p r ∧ Q r)) = #(fam t P) := by
  rw [prepend d h test, card_image_of_injOn (join_inj d h)]

theorem endpoints (h : 2 ≤ #s) :
    ∃ a b t, a < b ∧ s = {a,b} ∪ t ∧ (∀ i ∈ t, a < i ∧ i < b) := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  let a := s.min' hn
  let b := s.max' hn
  have low := fun i hi => s.min'_le i hi
  have top := fun i hi => s.le_max' i hi
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have ab : a < b := by
    by_contra! H
    have hs : s ⊆ {a} := by
      intro i hi
      have : a ≤ i := low i hi
      have : i ≤ b := top i hi
      simp only [mem_singleton]
      omega
    have := card_le_card hs
    simp at this
    omega
  refine ⟨a,b,s \ {a,b},ab,?_,?_⟩
  · exact (union_sdiff_of_subset (show ({a,b} : Labels) ⊆ s by intro i hi; simp at hi; rcases hi with rfl|rfl <;> assumption)).symm
  · intro i hi
    simp at hi
    have : a ≤ i := low i hi.1
    have : i ≤ b := top i hi.1
    omega

theorem end_disj (H : ∀ i ∈ t, a < i ∧ i < b) : Disjoint ({a,b} : Labels) t := by
  simp only [disjoint_insert_left,disjoint_singleton_left]
  exact ⟨fun h => lt_irrefl a (H a h).1,fun h => lt_irrefl b (H b h).2⟩

theorem end_count (ab : a < b) (H : ∀ i ∈ t, a < i ∧ i < b) :
    #(({a,b} : Labels) ∪ t) = #t + 2 := by
  rw [card_union_of_disjoint (end_disj H)]
  simp [ab.ne,Nat.add_comm]

theorem down_pair (ab : a < b) (H : ∀ i ∈ t, a < i ∧ i < b)
    (hq : Cover t q) : Down (join (swapP a b) q) ↔ Down q := by
  refine ⟨fun h _ _ _ _ e f => h (.inr e) (.inr f),?_⟩
  rintro h i j v w (e|e) (f|f) <;> intro ij vw
  · unfold swapP at *; omega
  · have := H j (hq.left f)
    have := H w (hq.right f)
    unfold swapP at e; omega
  · have := H i (hq.left e)
    have := H v (hq.right e)
    unfold swapP at f; omega
  · exact h e f ij vw

theorem down_card (s : Labels) : #(fam s Down) = 1 := by
  by_cases small : #s ≤ 1
  · by_cases emp : #s = 0
    · have : s = ∅ := card_eq_zero.mp emp
      subst s
      have he : Cover ∅ (fun _ _ => False) := by constructor <;> simp
      apply card_eq_one.mpr
      refine ⟨fun _ _ => False,?_⟩
      ext p
      simp only [mem_fam,mem_singleton]
      constructor
      · intro hp
        funext i j
        exact propext (iff_false_intro fun h => Finset.not_mem_empty i (hp.1.left h))
      · rintro rfl
        exact ⟨he,by simp [Down]⟩
    obtain ⟨a,rfl⟩ := card_eq_one.mp (show #s = 1 by omega)
    apply card_eq_one.mpr
    refine ⟨single a,?_⟩
    ext p
    simp only [mem_fam,mem_singleton]
    constructor
    · intro hp
      obtain ⟨j,hj⟩ := hp.1.out (mem_singleton_self a)
      have hh := mem_singleton.mp (hp.1.right hj)
      subst j
      funext i j
      apply propext
      exact ⟨fun e => ⟨mem_singleton.mp (hp.1.left e),mem_singleton.mp (hp.1.right e)⟩,
        by rintro ⟨rfl,rfl⟩; exact hj⟩
    · rintro rfl
      exact ⟨single_ok _,by unfold Down single; grind⟩
  obtain ⟨a,b,t,ab,rfl,H⟩ := endpoints (show 2 ≤ #s by omega)
  have eq : fam ({a,b} ∪ t) Down =
      fam ({a,b} ∪ t) (fun r => EdgeSub (swapP a b) r ∧ Down r) := by
    ext p
    simp only [mem_fam]
    refine ⟨?_,fun e => ⟨e.1,e.2.2⟩⟩
    rintro ⟨hp,hd⟩
    refine ⟨hp,?_,hd⟩
    have bounds : ∀ i ∈ ({a,b} : Labels) ∪ t, a ≤ i ∧ i ≤ b := by
      intro i hi
      simp only [mem_union,mem_insert,mem_singleton] at hi
      rcases hi with (rfl|rfl)|h
      · omega
      · omega
      · have := H i h; omega
    have aa : a ∈ ({a,b} : Labels) ∪ t := by simp
    have bb : b ∈ ({a,b} : Labels) ∪ t := by simp
    obtain ⟨j,hj⟩ := hp.out aa
    obtain ⟨i,hi⟩ := hp.inc bb
    have e : j = b := by
      have := (bounds i (hp.left hi)).1
      have := (bounds j (hp.right hj)).2
      apply Classical.byContradiction
      intro hne
      have : i ≠ a := fun h => hne (hp.src hj (h ▸ hi))
      exact hd hj hi (by omega) (by omega)
    subst j
    obtain ⟨x,hx⟩ := hp.inc aa
    obtain ⟨y,hy⟩ := hp.out bb
    have ex : x = b := by
      have := (bounds x (hp.left hx)).2
      have := (bounds y (hp.right hy)).1
      apply Classical.byContradiction
      intro hne
      have : y ≠ a := fun h => hne (hp.tgt hx (h ▸ hy))
      exact hd hx hy (by omega) (by omega)
    subst x
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> assumption
  rw [eq,peel_card (end_disj H) (swap_ok a b) (fun _ h => down_pair ab H h)]
  exact down_card t
termination_by #s
decreasing_by rw [show s = {a,b} ∪ t by assumption, end_count ab H]; omega

end

/-! ## The outer two intervals left by a 3-cycle

Call labels below b low, the others high. There is no high-to-high edge.
An ascent must cross the cut in at least one of its coordinates.
We may peel an outer low/high pair at either end, or a pair of extreme low
labels. The exceptional case is a 3-cycle using both low extremes and the
only high label. The link with the original avoidance test is proved below.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

def Cross (b : ℕ) (p : Plot) :=
  (∀ ⦃i j⦄, p i j → i < b ∨ j < b) ∧
  ∀ ⦃i j v w⦄, p i v → p j w → i < j → v < w →
    (i < b ∧ b ≤ j) ∨ (v < b ∧ b ≤ w)

theorem cross_remove (b : ℕ) (p q : Plot) (h : Cross b (join p q)) : Cross b q :=
  ⟨fun _ _ e => h.1 (.inr e),fun _ _ _ _ e f => h.2 (.inr e) (.inr f)⟩

theorem Cross.tri (h : Cross b p) (i j k : ℕ)
    (e : p i j) (f : p j k) (g : p k i) (w : Oriented i j k) :
    (i < j ∧ j < b ∧ b ≤ k) ∨ (k < i ∧ i < b ∧ b ≤ j) ∨
    (j < k ∧ k < b ∧ b ≤ i) := by
  have := h.1 e
  have := h.1 f
  have := h.1 g
  have := h.2 e f
  have := h.2 f g
  have := h.2 g e
  unfold Oriented at w
  omega

def Outer (b a f : ℕ) (s : Labels) :=
  (∀ i ∈ s, (i < b → a < i) ∧ (b ≤ i → i < f)) ∨
  (∀ i ∈ s, (i < b → i < a) ∧ (b ≤ i → f < i))

theorem cross_outer (ab : a < b) (bf : b ≤ f)
    (h : Outer b a f t) (hq : Cover t q) :
    Cross b (join (swapP a f) q) ↔ Cross b q := by
  refine ⟨cross_remove _ _ _,fun hc => ⟨?_,?_⟩⟩
  · rintro i j (e|e)
    · unfold swapP at e; omega
    · exact hc.1 e
  · rintro i j v w (e|e) (g|g) ij vw
    · unfold swapP at *; omega
    · have := hc.1 g
      unfold swapP at e
      rcases h with h|h <;> have := h j (hq.left g) <;> have := h w (hq.right g) <;> omega
    · have := hc.1 e
      unfold swapP at g
      rcases h with h|h <;> have := h i (hq.left e) <;> have := h v (hq.right e) <;> omega
    · exact hc.2 e g ij vw

theorem cross_inner (hd : d < b) (ad : a < d) (H : ∀ i ∈ t, i < b → a < i ∧ i < d)
    (hq : Cover t q) :
    Cross b (join (swapP a d) q) ↔ Cross b q := by
  refine ⟨cross_remove _ _ _,fun hc => ⟨?_,?_⟩⟩
  · rintro i j (e|e)
    · unfold swapP at e; omega
    · exact hc.1 e
  · rintro i j v w (e|e) (g|g) ij vw
    · unfold swapP at *; omega
    · have := H j (hq.left g)
      have := H w (hq.right g)
      unfold swapP at e; omega
    · have := H i (hq.left e)
      have := H v (hq.right e)
      unfold swapP at g; omega
    · exact hc.2 e g ij vw

theorem cross_triple (ad : a < d) (hd : d < b) (bf : b ≤ f)
    (H : ∀ i ∈ t, a < i ∧ i < d) (hq : Cover t q) :
    Cross b (join (tri a d f) q) ↔ Down q := by
  constructor
  · intro h i j v w e g ij vw
    have := h.2 (.inr e) (.inr g) ij vw
    have := H j (hq.left g)
    have := H w (hq.right g)
    omega
  · intro hc
    constructor
    · rintro i j (e|e)
      · unfold tri at e; omega
      · have := H i (hq.left e); omega
    · rintro i j v w (e|e) (g|g) ij vw
      · unfold tri at *; omega
      · have := H j (hq.left g)
        have := H w (hq.right g)
        unfold tri at e; omega
      · have := H i (hq.left e)
        have := H v (hq.right e)
        unfold tri at g; omega
      · exact (hc e g ij vw).elim

theorem cross_ends (hp : Cover s p) (h : Cross b p) (ha : a ∈ s) (hd : d ∈ s)
    (hf : f ∈ s) (he : e ∈ s) (ad : a < d) (db : d < b) (be : b ≤ e)
    (bounds : ∀ i ∈ s, (i < b → a ≤ i ∧ i ≤ d) ∧ (b ≤ i → e ≤ i ∧ i ≤ f)) :
    EdgeSub (swapP a f) p ∨ EdgeSub (swapP d e) p ∨ EdgeSub (swapP a d) p ∨
      (e = f ∧ EdgeSub (tri a d f) p) := by
  have bf := (bounds e he).2 be
  have hh : e ≤ f := bf.2
  have first : ∀ i, p a i → b ≤ i → i = f := by
    intro i hi bi
    obtain ⟨j,hj⟩ := hp.inc hf
    have := h.1 hj
    have := (bounds i (hp.right hi)).2 bi
    have := (bounds j (hp.left hj)).1
    have := h.2 hi hj
    have := fun h' : j = a => hp.src hi (h' ▸ hj)
    omega
  have last : ∀ i, p i d → b ≤ i → i = e := by
    intro i hi bi
    obtain ⟨j,hj⟩ := hp.out he
    have := h.1 hj
    have := (bounds i (hp.left hi)).2 bi
    have := (bounds j (hp.right hj)).1
    have := h.2 hj hi
    have := fun h' : j = d => hp.tgt hi (h' ▸ hj)
    omega
  obtain ⟨i,hi⟩ := hp.out ha
  obtain ⟨j,hj⟩ := hp.inc hd
  by_cases bi : b ≤ i
  · have ei := first _ hi bi
    have fa : p f a := by
      rcases hp.cyc hi with h'|h'|⟨k,k₁,k₂,w⟩
      · omega
      · exact ei ▸ h'
      · have := h.tri _ _ _ hi k₁ k₂ w
        have := (bounds k (hp.left k₂)).1
        omega
    left
    unfold EdgeSub swapP; grind
  by_cases bj : b ≤ j
  · have ej := last _ hj bj
    have de : p d e := by
      rcases hp.cyc hj with h'|h'|⟨k,k₁,k₂,w⟩
      · omega
      · exact ej ▸ h'
      · have := h.tri _ _ _ hj k₁ k₂ w
        have := (bounds k (hp.left k₂)).1
        omega
    right; left
    unfold EdgeSub swapP; grind
  have eq : i = d := by
    have := (bounds i (hp.right hi)).1
    have := (bounds j (hp.left hj)).1
    have := h.2 hi hj
    have := fun h' : j = a => hp.src hi (h' ▸ hj)
    omega
  subst i
  right; right
  rcases hp.cyc hi with eq|r|⟨k,k₁,k₂,w⟩
  · omega
  · left; unfold EdgeSub swapP; grind
  have bk : b ≤ k := by have := h.tri _ _ _ hi k₁ k₂ w; omega
  obtain ⟨x,hx⟩ := hp.out hf
  obtain ⟨y,hy⟩ := hp.inc he
  have := h.1 hx
  have := h.1 hy
  have := (bounds x (hp.right hx)).1
  have := (bounds y (hp.left hy)).1
  have := h.2 k₂ hx
  have := h.2 hy k₁
  have := fun h' : x = a => hp.tgt k₂ (h' ▸ hx)
  have := fun h' : y = d => hp.src k₁ (h' ▸ hy)
  have : e = f ∧ k = f := by omega
  right
  refine ⟨this.1,?_⟩
  unfold EdgeSub tri; grind

end

/-! ## Inclusion-exclusion at the two ends

The first two choices in cross_ends overlap exactly when both prescribed
transpositions occur. T(m,n) counts the block with m low and n high labels.
The signed recurrence is written in ℤ to keep the subtraction exact.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

def Separated (b : ℕ) (l u : Labels) := (∀ i ∈ l, i < b) ∧ ∀ i ∈ u, b ≤ i

def part (s : Labels) (b : ℕ) (q : Plot) :=
  fam s (fun p => EdgeSub q p ∧ Cross b p)

theorem part_cut (hs : s ⊆ t) (h : Cover s p) {P : Plot → Prop}
    (test : ∀ q, Cover (t \ s) q → (Cross b (join p q) ↔ P q)) :
    #(part t b p) = #(fam (t \ s) P) := by
  have e := peel_card (show Disjoint s (t \ s) from disjoint_sdiff_self_right) h test
  rw [union_sdiff_of_subset hs] at e
  exact e

theorem part_rec (ad : a < d) (db : d < b) (be : b ≤ e)
    (ha : a ∈ s) (hd : d ∈ s) (he : e ∈ s) (hf : f ∈ s)
    (H : ∀ i ∈ s, (i < b → a ≤ i ∧ i ≤ d) ∧ (b ≤ i → e ≤ i ∧ i ≤ f)) :
    #(fam s (Cross b)) + #(part s b (join (swapP a f) (swapP d e))) =
    #(part s b (swapP a f)) + #(part s b (swapP d e)) + #(part s b (swapP a d)) +
      (if e = f then #(part s b (tri a d f)) else 0) := by
  let A := part s b (swapP a f)
  let B := part s b (swapP d e)
  let C := part s b (swapP a d)
  let D := if e = f then part s b (tri a d f) else ∅
  have ef := ((H e he).2 be).2
  have DD : ∀ p, p ∈ D ↔ Cover s p ∧ (e = f ∧ EdgeSub (tri a d f) p) ∧ Cross b p := by
    intro p
    by_cases h : e = f <;> simp [D,part,h]
  have union : fam s (Cross b) = A ∪ B ∪ C ∪ D := by
    ext p
    simp only [mem_union,DD,A,B,C,part,mem_fam]
    constructor
    · rintro ⟨hp,hc⟩
      have := cross_ends hp hc ha hd hf he ad db be H
      tauto
    · tauto
  have inter : part s b (join (swapP a f) (swapP d e)) = A ∩ B := by
    ext p
    simp only [mem_inter,A,B,part,mem_fam,EdgeSub,join]
    grind
  have disC : Disjoint (A ∪ B) C := by
    rw [disjoint_left]
    intro p h h'
    simp only [A,B,C,part,mem_union,mem_fam] at h h'
    have h1 : p a d := h'.2.1 (.inl ⟨rfl,rfl⟩)
    have h2 : p d a := h'.2.1 (.inr ⟨rfl,rfl⟩)
    rcases h with x|x
    · have := h'.1.src h1 (x.2.1 (.inl ⟨rfl,rfl⟩)); omega
    · have := h'.1.src h2 (x.2.1 (.inl ⟨rfl,rfl⟩)); omega
  have disD : Disjoint (A ∪ B ∪ C) D := by
    rw [disjoint_left]
    intro p h h'
    simp only [DD,A,B,C,part,mem_union,mem_fam] at h h'
    have h1 : p a d := h'.2.1.2 (.inl ⟨rfl,rfl⟩)
    have h2 : p d f := h'.2.1.2 (.inr (.inl ⟨rfl,rfl⟩))
    rcases h with (x|x)|x
    · have := h'.1.src h1 (x.2.1 (.inl ⟨rfl,rfl⟩)); omega
    · have := h'.1.tgt h1 (x.2.1 (.inr ⟨rfl,rfl⟩)); omega
    · have := h'.1.src h2 (x.2.1 (.inr ⟨rfl,rfl⟩)); omega
  have dc : (if e = f then #(part s b (tri a d f)) else 0) = #D := by
    unfold D; split <;> simp
  rw [union,inter,card_union_of_disjoint disD,card_union_of_disjoint disC,dc]
  change _ = #A + #B + #C + #D
  have := card_union_add_card_inter A B
  omega

def T (m n : ℕ) : ℤ :=
  match m,n with
  | _,0 => 1
  | 0,_+1 => 0
  | 1,n+1 => if n = 0 then 1 else 0
  | m+2,n+1 => 2*T (m+1) n + T m (n+1) + (if n = 0 then 1 else -T m (n-1))

theorem small_block (sep : Separated b l u) (hl : #l ≤ 1) :
    (#(fam (l ∪ u) (Cross b)) : ℤ) = T #l #u := by
  obtain ⟨L,U⟩ := sep
  by_cases emp : #u = 0
  · have := card_eq_zero.mp emp
    subst u
    have eq : fam l (Cross b) = fam l Down := by
      ext p
      simp only [mem_fam]
      refine ⟨?_,?_⟩
      · rintro ⟨hp,h⟩
        refine ⟨hp,?_⟩
        intro i j v w e g ij vw
        have := h.2 e g ij vw
        have := L j (hp.left g)
        have := L w (hp.right g)
        omega
      · rintro ⟨hp,h⟩
        exact ⟨hp,fun _ _ x => .inl (L _ (hp.left x)),
          fun _ _ _ _ e g ij vw => (h e g ij vw).elim⟩
    simp [eq,down_card,T]
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < #u by omega)
  have bf := U f hf
  by_cases el : #l = 0
  · have cl : fam (l ∪ u) (Cross b) = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro p hp
      obtain ⟨h,k⟩ := mem_fam.mp hp
      obtain ⟨j,hj⟩ := h.out (mem_union_right _ hf)
      have t := h.right hj
      rw [card_eq_zero.mp el,empty_union] at t
      have := U j t
      have := k.1 hj
      omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero emp
    rw [cl,el,hn,T]; simp
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show #l = 1 by omega)
  have ab := L a (mem_singleton_self _)
  have aux : ∀ p ∈ fam ({a} ∪ u) (Cross b), ∀ i ∈ u, p i a ∧ p a i := by
    intro p hp i hi
    obtain ⟨h,k⟩ := mem_fam.mp hp
    have bi := U i hi
    obtain ⟨j,hj⟩ := h.out (mem_union_right _ hi)
    obtain ⟨v,hv⟩ := h.inc (mem_union_right _ hi)
    have := k.1 hj
    have := k.1 hv
    have ej := h.right hj
    have ev := h.left hv
    simp only [mem_union,mem_singleton] at ej ev
    have : j = a ∧ v = a := by grind
    exact ⟨this.1 ▸ hj,this.2 ▸ hv⟩
  by_cases one : #u = 1
  · have uf : u = {f} := by
      obtain ⟨x,hx⟩ := card_eq_one.mp one
      rw [hx] at hf
      rw [hx,mem_singleton.mp hf]
    have eq : fam ({a} ∪ u) (Cross b) = {swapP a f} := by
      ext p
      rw [mem_singleton]
      constructor
      · intro hp
        obtain ⟨x,y⟩ := aux p hp f hf
        have h := (mem_fam.mp hp).1
        funext i j
        apply propext
        constructor
        · intro g
          have hi := h.left g
          simp [uf] at hi
          rcases hi with rfl|rfl
          · exact .inl ⟨rfl,h.src g y⟩
          · exact .inr ⟨rfl,h.src g x⟩
        · unfold swapP; grind
      · rintro rfl
        rw [mem_fam,uf,show ({a} : Labels) ∪ {f} = {a,f} by ext; simp]
        exact ⟨swap_ok _ _, by unfold Cross swapP; grind⟩
    rw [eq,one,card_singleton,card_singleton,T]; simp
  have eq : fam ({a} ∪ u) (Cross b) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    have sub : u ⊆ {f} := by
      intro i hi
      exact mem_singleton.mpr ((mem_fam.mp hp).1.src (aux p hp i hi).2 (aux p hp f hf).2)
    have := card_le_card sub
    rw [card_singleton] at this
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero emp
  rw [eq,card_singleton,hn,T,if_neg (by omega)]
  simp

end

/-! ## Proof of the block recurrence

Induct on the number of low labels. The intersection of the two outer
choices costs two low and two high labels. With one high label the
intersection is empty and the exceptional 3-cycle contributes one.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

theorem low_only (L : ∀ i ∈ l, i < b) :
    (#(fam l (Cross b)) : ℤ) = 1 := by
  have eq : fam l (Cross b) = fam l Down := by
    ext p
    simp only [mem_fam]
    refine ⟨?_,?_⟩
    · rintro ⟨hp,h⟩
      refine ⟨hp,?_⟩
      intro i j v w e g ij vw
      have := h.2 e g ij vw
      have := L j (hp.left g)
      have := L w (hp.right g)
      omega
    · rintro ⟨hp,h⟩
      exact ⟨hp,fun _ _ x => .inl (L _ (hp.left x)),
        fun _ _ _ _ e g ij vw => (h e g ij vw).elim⟩
  rw [eq,down_card]; simp

theorem rem_one (sep : Separated b l u) (ha : a ∈ l) (hf : f ∈ u)
    (H : Outer b a f ((l ∪ u) \ {a,f})) :
    #(part (l ∪ u) b (swapP a f)) = #(fam ((l.erase a) ∪ (u.erase f)) (Cross b)) := by
  have sub : ({a,f} : Labels) ⊆ l ∪ u := by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ha,hf]
  have ab := sep.1 a ha
  have bf := sep.2 f hf
  rw [part_cut sub (swap_ok a f) (fun q h => cross_outer ab bf H h)]
  have fl : f ∉ l := fun h => not_le_of_gt (sep.1 f h) bf
  have au : a ∉ u := fun h => not_le_of_gt ab (sep.2 a h)
  have eq : (l ∪ u) \ {a,f} = (l.erase a) ∪ (u.erase f) := by
    ext; simp; grind
  rw [eq]

theorem cross_count {l u : Labels} (sep : Separated b l u) :
    (#(fam (l ∪ u) (Cross b)) : ℤ) = T #l #u := by
  by_cases small : #l ≤ 1
  · exact small_block sep small
  have L := sep.1
  have U := sep.2
  by_cases emp : #u = 0
  · have := card_eq_zero.mp emp
    subst u; rw [union_empty,card_empty,T,low_only L]
  obtain ⟨a,d,z,ad,eq,hz⟩ := endpoints (show 2 ≤ #l by omega)
  have ha : a ∈ l := by rw [eq]; simp
  have hd : d ∈ l := by rw [eq]; simp
  have db := L d hd
  have al := L a ha
  have hn : u.Nonempty := card_pos.mp (by omega)
  let e := u.min' hn
  let f := u.max' hn
  have he : e ∈ u := min'_mem _ _
  have hf : f ∈ u := max'_mem _ _
  have be := U e he
  have bf := U f hf
  have hl : #l = #z+2 := by rw [eq,end_count ad hz]
  obtain ⟨n,hu⟩ := Nat.exists_eq_succ_of_ne_zero emp
  have H : ∀ i ∈ l ∪ u, (i < b → a ≤ i ∧ i ≤ d) ∧ (b ≤ i → e ≤ i ∧ i ≤ f) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · have := L i h
      rw [eq] at h; simp only [mem_union,mem_insert,mem_singleton] at h
      rcases h with (rfl|rfl)|h
      · omega
      · omega
      · have := hz i h; omega
    · have := U i h
      exact ⟨by omega,fun _ => ⟨u.min'_le i h,u.le_max' i h⟩⟩
  have Id := part_rec ad db be (mem_union_left u ha) (mem_union_left u hd)
    (mem_union_right l he) (mem_union_right l hf) H
  have left : Outer b a f ((l ∪ u) \ {a,f}) := by
    left; intro i hi
    have := H i (mem_sdiff.mp hi).1
    have t := (mem_sdiff.mp hi).2; simp at t; omega
  have right : Outer b d e ((l ∪ u) \ {d,e}) := by
    right; intro i hi
    have := H i (mem_sdiff.mp hi).1
    have t := (mem_sdiff.mp hi).2; simp at t; omega
  have hla := card_erase_of_mem ha
  have hld := card_erase_of_mem hd
  have hue := card_erase_of_mem he
  have huf := card_erase_of_mem hf
  have A : (#(part (l ∪ u) b (swapP a f)) : ℤ) = T (#z+1) n := by
    rw [rem_one sep ha hf left,cross_count
      (show Separated b (l.erase a) (u.erase f) from
        ⟨fun i hi => L i (mem_erase.mp hi).2,fun i hi => U i (mem_erase.mp hi).2⟩)]
    congr 1 <;> omega
  have B : (#(part (l ∪ u) b (swapP d e)) : ℤ) = T (#z+1) n := by
    rw [rem_one sep hd he right,cross_count
      (show Separated b (l.erase d) (u.erase e) from
        ⟨fun i hi => L i (mem_erase.mp hi).2,fun i hi => U i (mem_erase.mp hi).2⟩)]
    congr 1 <;> omega
  have sub : ({a,d} : Labels) ⊆ l ∪ u := by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ha,hd]
  have R : (l ∪ u) \ {a,d} = z ∪ u := by
    have d1 := end_disj hz
    have d2 : Disjoint ({a,d} : Labels) u := by
      simp only [disjoint_insert_left,disjoint_singleton_left]
      exact ⟨fun h => not_le_of_gt al (U _ h),fun h => not_le_of_gt db (U _ h)⟩
    rw [eq,union_assoc,union_sdiff_cancel_left (disjoint_union_right.mpr ⟨d1,d2⟩)]
  have Lz : ∀ i ∈ z, i < b := fun i h => lt_trans (hz i h).2 db
  have C : (#(part (l ∪ u) b (swapP a d)) : ℤ) = T #z (n+1) := by
    have F : ∀ i ∈ (l ∪ u) \ {a,d}, i < b → a < i ∧ i < d := by
      rw [R]; intro i hi ib
      rcases mem_union.mp hi with h|h
      · exact hz i h
      · exact (not_le_of_gt ib (U _ h)).elim
    rw [part_cut sub (swap_ok a d) (fun _ h => cross_inner db ad F h),R,
      cross_count (show Separated b z u from ⟨Lz,U⟩),hu]
  have E : e = f ↔ n = 0 := by
    constructor
    · intro h
      have su : u = {e} := by
        ext i
        rw [mem_singleton]
        exact ⟨fun hi => le_antisymm ((u.le_max' i hi).trans_eq h.symm) (u.min'_le i hi),
          fun hi => hi.symm ▸ he⟩
      rw [su,card_singleton] at hu; omega
    · intro h
      obtain ⟨i,hi⟩ := card_eq_one.mp (show #u = 1 by omega)
      exact (mem_singleton.mp (hi ▸ he : e ∈ ({i} : Labels))).trans
        (mem_singleton.mp (hi ▸ hf : f ∈ ({i} : Labels))).symm
  let X := join (swapP a f) (swapP d e)
  rw [hl,hu,T]
  by_cases ef : e = f
  · have en := E.mp ef
    have zero : #(part (l ∪ u) b X) = 0 := by
      rw [card_eq_zero,eq_empty_iff_forall_not_mem]
      intro p hp
      obtain ⟨h,g,_⟩ := mem_fam.mp hp
      have p1 : p f a := g (.inl (.inr ⟨rfl,rfl⟩))
      have p2 : p f d := g (.inr (.inr ⟨ef.symm,rfl⟩))
      exact ad.ne (h.src p1 p2)
    have D : #(part (l ∪ u) b (tri a d f)) = 1 := by
      have sub' : ({a,d,f} : Labels) ⊆ l ∪ u := by
        intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ha,hd,hf]
      have F : ∀ i ∈ (l ∪ u) \ {a,d,f}, a < i ∧ i < d := by
        intro i hi
        have := H i (mem_sdiff.mp hi).1
        have t := (mem_sdiff.mp hi).2; simp at t; omega
      rw [part_cut sub' (tri_ok ad (lt_of_lt_of_le db bf)) (fun _ h => cross_triple ad db bf F h),down_card]
    rw [if_pos ef,D] at Id
    rw [if_pos en]
    unfold X at zero
    omega
  · have en := E.not.mp ef
    have dis : Disjoint ({a,f} : Labels) {d,e} := by
      simp; omega
    have D : (#(part (l ∪ u) b X) : ℤ) = T #z (n-1) := by
      have sub1 : ({a,f} : Labels) ⊆ l ∪ u := by
        intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [ha,hf]
      have sub2 : ({d,e} : Labels) ⊆ l ∪ u := by
        intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [hd,he]
      let r : Labels := (l ∪ u) \ ({a,f} ∪ {d,e})
      have test : ∀ q, Cover r q → (Cross b (join X q) ↔ Cross b q) := by
        intro q hq
        have ex : join X q = join (swapP a f) (join (swapP d e) q) := by
          funext i j; exact propext or_assoc
        have sr : r ⊆ (l ∪ u) \ {d,e} := by
          intro i hi; simp [r] at hi; simp; tauto
        have ds : Disjoint ({d,e} : Labels) r := by
          exact disjoint_sdiff_self_right.mono_left (show ({d,e} : Labels) ⊆ {a,f} ∪ {d,e} from subset_union_right)
        have sg : ({d,e} : Labels) ∪ r ⊆ (l ∪ u) \ {a,f} := by
          intro i hi
          rcases mem_union.mp hi with h|h
          · exact mem_sdiff.mpr ⟨sub2 h,disjoint_left.mp dis.symm h⟩
          · simp [r] at h; simp; tauto
        rw [ex,cross_outer al bf (Or.inl (fun i hi => (show ∀ j ∈ (l ∪ u) \ {a,f},
          (j < b → a < j) ∧ (b ≤ j → j < f) by
            intro j hj; have := H j (mem_sdiff.mp hj).1
            have v := (mem_sdiff.mp hj).2; simp at v; omega) i (sg hi)))
          ((swap_ok _ _).joined hq ds)]
        apply cross_outer db be _ hq
        right; intro i hi
        have := H i (mem_sdiff.mp (sr hi)).1
        have v := (mem_sdiff.mp (sr hi)).2; simp at v; omega
      have same : r = z ∪ ((u.erase f).erase e) := by
        have ez : e ∉ z := fun h => not_le_of_gt (Lz e h) be
        have fz : f ∉ z := fun h => not_le_of_gt (Lz f h) bf
        unfold r; ext i
        have := Finset.ext_iff.mp R i
        simp at this ⊢
        clear * - ez fz this
        grind
      have ec := card_erase_of_mem (show e ∈ u.erase f from mem_erase.mpr ⟨ef,he⟩)
      rw [part_cut (union_subset sub1 sub2) ((swap_ok a f).joined (swap_ok d e) dis) test,
        show (l ∪ u) \ ({a,f} ∪ {d,e}) = _ from same,
        cross_count (show Separated b z ((u.erase f).erase e) from
          ⟨Lz,fun i hi => U i (mem_erase.mp (mem_erase.mp hi).2).2⟩)]
      congr 1; omega
    rw [if_neg ef] at Id
    rw [if_neg en]
    unfold X at D
    omega
termination_by #l
decreasing_by all_goals omega

end

/-! ## The insertion statistic

A threshold k is active if the first point of each ascent has both
coordinates below k. Equivalently, the final positions starting at k
decrease, and values at least k occur in decreasing order. The number of
active labels is the statistic M. For a missing label b with t labels
above it, adding the pair (minimum,b) is legal exactly when t ≤ M.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

def Active (p : Plot) (k : ℕ) :=
  ∀ ⦃i j v w⦄, p i v → p j w → i < j → v < w → i < k ∧ v < k

def slots (s : Labels) (p : Plot) := #(s.filter (Active p))
def above (s : Labels) (b : ℕ) := #(s.filter (b < ·))

theorem down_slots (h : Down p) : slots s p = #s := by
  have act : ∀ k, Active p k := fun _ _ _ _ _ e g ij vw => (h e g ij vw).elim
  rw [slots,filter_eq_self.mpr (fun k _ => act k)]

theorem slots_le (s : Labels) (p : Plot) : slots s p ≤ #s := card_filter_le _ _

theorem active_iff (h : Cover s p) (hb : b ∉ s) :
    Active p b ↔ above s b ≤ slots s p := by
  unfold slots above
  constructor
  · intro act
    apply card_le_card
    intro i hi
    obtain ⟨hs,bi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hs,?_⟩
    intro j k v w e g jk vw
    have := act e g jk vw
    omega
  · intro H i j v w e g ij vw
    by_contra hi
    have hi' : i ≠ b := fun r => hb (r ▸ h.left e)
    have hv' : v ≠ b := fun r => hb (r ▸ h.right e)
    suffices hsub : (s.filter (Active p)) ⊂ s.filter (b < ·) from
      (Nat.not_lt.mpr H) (card_lt_card hsub)
    constructor
    · intro k hk
      obtain ⟨hs,act⟩ := mem_filter.mp hk
      have := act e g ij vw
      exact mem_filter.mpr ⟨hs,by omega⟩
    · intro sub
      by_cases bi : b < i
      · have := (mem_filter.mp (sub (mem_filter.mpr ⟨h.left e,bi⟩))).2 e g ij vw
        omega
      · have := (mem_filter.mp (sub (mem_filter.mpr ⟨h.right e,show b < v by omega⟩))).2 e g ij vw
        omega

theorem slots_fixed (H : ∀ i ∈ t, a < i) (hq : Cover t q) :
    Avoid (join (single a) q) ↔ Down q := by
  constructor
  · intro h i j v w e g ij vw
    exact h (.inl ⟨rfl,rfl⟩) (.inr e) (.inr g) (H i (hq.left e)) ij (H v (hq.right e)) vw
  · rintro hd i j k v w x (e|e) (g|g) (h|h) ij jk vw wx
    all_goals first | exact hd e g ij vw | exact hd g h jk wx |
      (try have := H i (hq.left e))
      (try have := H j (hq.left g))
      unfold single at *
      omega

theorem fixed_value (H : ∀ i ∈ t, a < i) (hq : Cover t q) (hd : Down q) (nt : t.Nonempty) :
    slots ({a} ∪ t) (join (single a) q) = #t := by
  suffices ({a} ∪ t : Labels).filter (Active (join (single a) q)) = t by rw [slots,this]
  ext k
  rw [mem_filter,mem_union,mem_singleton]
  constructor
  · rintro ⟨rfl|h,act⟩
    · obtain ⟨i,hi⟩ := nt
      obtain ⟨j,hj⟩ := hq.out hi
      have := act (.inl ⟨rfl,rfl⟩) (.inr hj) (H i hi) (H j (hq.right hj))
      omega
    · exact h
  · intro h
    have := H k h
    refine ⟨.inr h,?_⟩
    rintro i j v w (e|e) (g|g) ij vw
    all_goals first | exact (hd e g ij vw).elim | (unfold single at *; omega)

theorem swap_test (hb : b ∉ t) (H : ∀ i ∈ t, a < i) (hq : Cover t q) :
    Avoid (join (swapP a b) q) ↔ Avoid q ∧ Active q b := by
  constructor
  · intro h
    refine ⟨fun _ _ _ _ _ _ e f g => h (.inr e) (.inr f) (.inr g),?_⟩
    intro i j v w e f ij vw
    have : ¬b < v := fun z => h (.inl (.inl ⟨rfl,rfl⟩)) (.inr e) (.inr f) (H i (hq.left e)) ij z vw
    have : ¬b < i := fun z => h (.inl (.inr ⟨rfl,rfl⟩)) (.inr e) (.inr f) z ij (H v (hq.right e)) vw
    have : i ≠ b := fun r => hb (r ▸ hq.left e)
    have : v ≠ b := fun r => hb (r ▸ hq.right e)
    omega
  · rintro ⟨h,act⟩ i j k v w x (e|e) (f|f) (g|g) ij jk vw wx
    all_goals first | exact h e f g ij jk vw wx |
      (try have := H i (hq.left e))
      (try have := H v (hq.right e))
      (try have := H j (hq.left f))
      (try have := H w (hq.right f))
      (try have := act f g jk wx)
      unfold swapP at *
      omega

theorem pair_value (ab : a < b) (H : ∀ i ∈ t, a < i) (hq : Cover t q)
    (hb : b ∉ t) (ha : Active q b) :
    slots ({a,b} ∪ t) (join (swapP a b) q) =
    if above t b = 0 then (if Down q then #t + 2 else slots t q + 1) else above t b := by
  have ds : Disjoint ({a,b} : Labels) t := by
    simp only [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun h => lt_irrefl _ (H a h),hb⟩
  split
  next h =>
    have high : ∀ i ∈ t, a < i ∧ i < b := by
      intro i hi
      have : i ≠ b := fun r => hb (r ▸ hi)
      have nothi : ¬ b < i := fun e => Finset.not_mem_empty i
        (card_eq_zero.mp h ▸ (mem_filter.mpr ⟨hi,e⟩ : i ∈ t.filter (b < ·)))
      exact ⟨H i hi,by omega⟩
    split
    next hd => rw [down_slots ((down_pair ab high hq).mpr hd),end_count ab high]
    next hd =>
      have test : ∀ k, Active (join (swapP a b) q) k ↔ Active q k := by
        intro k
        refine ⟨fun act _ _ _ _ e f => act (.inr e) (.inr f),?_⟩
        rintro act i j v w (e|e) (f|f) ij vw
        · unfold swapP at *; omega
        · have := high j (hq.left f); have := high w (hq.right f)
          unfold swapP at e; omega
        · have := high i (hq.left e); have := high v (hq.right e)
          unfold swapP at f; omega
        · exact act e f ij vw
      have na : ¬Active q a := by
        intro act
        apply hd
        intro i j v w e f ij vw
        have := act e f ij vw
        have := H i (hq.left e)
        omega
      have eq : ({a,b} ∪ t : Labels).filter (Active (join (swapP a b) q)) =
          insert b (t.filter (Active q)) := by
        ext i
        simp only [mem_filter,mem_union,mem_insert,mem_singleton,test]
        grind
      rw [slots,eq,card_insert_of_not_mem (by simp [hb])]
      rfl
  next h =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(t.filter (b < ·)) by unfold above at h; omega)
    obtain ⟨hi,bi⟩ := mem_filter.mp hi
    obtain ⟨v,hv⟩ := hq.out hi
    have eq : ({a,b} ∪ t : Labels).filter (Active (join (swapP a b) q)) = t.filter (b < ·) := by
      ext k
      simp only [mem_filter,mem_union,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hk,act⟩
        have := act (.inl (.inr ⟨rfl,rfl⟩)) (.inr hv) bi (H v (hq.right hv))
        exact ⟨by rcases hk with (rfl|rfl)|hk <;> first | omega | assumption,this.1⟩
      · rintro ⟨hk,bk⟩
        refine ⟨.inr hk,?_⟩
        rintro i j v w (e|e) (f|f) ij vw
        · unfold swapP at *; omega
        · unfold swapP at e; omega
        · unfold swapP at f; omega
        · have := ha e f ij vw; omega
    rw [slots,eq]; rfl

end

/-! ## Deleting the 3-cycle (a,b,c) containing the minimum a

The remaining labels split into low, middle and high at b and c.
The middle interval is reversed. The other two intervals form exactly
the Cross block. Necessity and sufficiency are proved separately.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

def Good (b c : ℕ) (i j : ℕ) := (i < b ∧ (j < b ∨ c < j)) ∨
  (c < i ∧ j < b) ∨ (b < i ∧ i < c ∧ b < j ∧ j < c)

def Space (a b c : ℕ) (s : Labels) := ∀ i ∈ s, a < i ∧ i ≠ b ∧ i ≠ c

theorem tri_space (ab : a < b) (bc : b < c) (H : Space a b c s)
    (hp : Cover s p) (h : Avoid (join (tri a b c) p)) :
    ∀ ⦃i j⦄, p i j → Good b c i j := by
  have ab' : join (tri a b c) p a b := .inl (.inl ⟨rfl,rfl⟩)
  have bc' : join (tri a b c) p b c := .inl (.inr (.inl ⟨rfl,rfl⟩))
  have weak : ∀ i j, p i j →
      (a < i ∧ a < j ∧ i ≠ b ∧ i ≠ c ∧ j ≠ b ∧ j ≠ c ∧
        (b < i → j < c) ∧ (i < b → j < b ∨ c < j)) := by
    intro i j g
    have := H i (hp.left g)
    have := H j (hp.right g)
    have : ¬(b < i ∧ c < j) := fun z => h ab' bc' (.inr g) ab z.1 bc z.2
    have : ¬(i < b ∧ b < j ∧ j < c) :=
      fun z => h ab' (.inr g) bc' (H _ (hp.left g)).1 z.1 z.2.1 z.2.2
    omega
  have sorted : ∀ i j k, p i j → p j k → p k i → i < j → j < k →
      i < b ∧ j < b ∧ c < k := by
    intro i j k e f _ ij jk
    have := H i (hp.left e)
    have := H j (hp.left f)
    have := H k (hp.right f)
    have : ¬ b < j := fun bj => h ab' (.inr e) (.inr f) (H i (hp.left e)).1 ij bj jk
    have : ¬ (j < b ∧ k < c) := fun z => h (.inr e) (.inr f) bc' ij z.1 jk z.2
    omega
  intro i j g
  unfold Good
  rcases hp.cyc g with rfl|e|⟨k,e,f,w⟩
  · have := weak _ _ g; omega
  · have := weak _ _ e; have := weak _ _ g; omega
  · rcases w with ⟨ij,jk⟩|⟨jk,ki⟩|⟨ki,ij⟩
    · have := sorted _ _ _ g e f ij jk; omega
    · have := sorted _ _ _ e f g jk ki; omega
    · have := sorted _ _ _ f g e ki ij; omega

def Rise (b c i v j w : ℕ) := i ≤ c ∧ v ≤ b ∧ (b ≤ j ∨ c ≤ w)

theorem tri_rise (H : Space a b c s)
    (hp : Cover s p) (h : Avoid (join (tri a b c) p)) :
    ∀ ⦃i j v w⦄, p i v → p j w → i < j → v < w → Rise b c i v j w := by
  intro i j v w e g ij vw
  have := H i (hp.left e)
  have := H v (hp.right e)
  have : ¬b < v := fun bv => h (.inl (.inl ⟨rfl,rfl⟩)) (.inr e) (.inr g) (H _ (hp.left e)).1 ij bv vw
  have : ¬c < i := fun ci => h (.inl (.inr (.inr ⟨rfl,rfl⟩))) (.inr e) (.inr g) ci ij (H _ (hp.right e)).1 vw
  have : ¬(j < b ∧ w < c) := fun z => h (.inr e) (.inr g) (.inl (.inr (.inl ⟨rfl,rfl⟩))) ij z.1 vw z.2
  unfold Rise
  omega

theorem tri_suff (ab : a < b) (bc : b < c) (H : Space a b c s)
    (hp : Cover s p) (G : ∀ ⦃i j⦄, p i j → Good b c i j)
    (R : ∀ ⦃i j v w⦄, p i v → p j w → i < j → v < w → Rise b c i v j w) :
    Avoid (join (tri a b c) p) := by
  have aux : ∀ ⦃i j v w⦄, join (tri a b c) p i v → join (tri a b c) p j w → i < j → v < w →
      i ≤ c ∧ v ≤ b ∧ (b ≤ j ∨ c ≤ w) ∧ (j ≤ c → b < w) := by
    rintro i j v w (e|e) (g|g) ij vw
    · unfold tri at e g; omega
    · have := G g
      have := H j (hp.left g)
      have := H w (hp.right g)
      unfold tri at e; unfold Good at *; omega
    · have := G e
      have := H i (hp.left e)
      have := H v (hp.right e)
      unfold tri at g; unfold Good at *; omega
    · have := R e g ij vw
      have := G g
      have := H i (hp.left e)
      unfold Rise Good at *
      omega
  intro i j k v w x e g h ij jk vw wx
  have := aux e g ij vw
  have := aux g h jk wx
  omega

def Middle (b c : ℕ) (i : ℕ) := b < i ∧ i < c

theorem tri_decompose (ab : a < b) (bc : b < c) (H : Space a b c s)
    (hp : Cover s p) (h : Avoid (join (tri a b c) p)) :
    ∃ q r, Cover (s.filter (Middle b c)) q ∧ Down q ∧
      Cover (s.filter fun i => ¬ Middle b c i) r ∧ Cross b r ∧ p = join q r := by
  have G := @tri_space _ _ _ _ _ ab bc H hp h
  have R := @tri_rise _ _ _ _ _ H hp h
  have cl : ∀ ⦃i j⦄, p i j → (i ∈ s.filter (Middle b c) ↔ j ∈ s.filter (Middle b c)) := by
    intro i j e
    have := G e
    simp only [mem_filter,hp.left e,hp.right e,true_and,Middle]
    unfold Good at *
    omega
  have q := hp.cut _ cl (filter_subset _ _)
  obtain ⟨r,hr,eq⟩ := hp.remove q (fun _ _ e => e.2)
  rw [show s \ s.filter (Middle b c) = s.filter (fun i => ¬Middle b c i) by ext; simp; tauto] at hr
  refine ⟨_,_,q,?_,hr,?_,eq⟩
  · rintro i j v w ⟨hi,e⟩ ⟨hj,g⟩ ij vw
    have := (mem_filter.mp hi).2
    have := R e g ij vw
    have := G e
    unfold Middle Rise Good at *
    omega
  · have sub : EdgeSub r p := by rw [eq]; exact fun _ _ e => .inr e
    constructor
    · intro i j e
      have := G (sub e)
      have := (mem_filter.mp (hr.left e)).2
      unfold Middle Good at *
      omega
    · intro i j v w e g ij vw
      have := G (sub e)
      have := R (sub e) (sub g) ij vw
      have := (mem_filter.mp (hr.left e)).2
      unfold Middle Good Rise at *
      omega

theorem tri_compose (ab : a < b) (bc : b < c) (H : Space a b c s)
    (hq : Cover (s.filter (Middle b c)) q) (hd : Down q)
    (hp : Cover (s.filter fun i => ¬ Middle b c i) p) (hc : Cross b p) :
    Avoid (join (tri a b c) (join q p)) := by
  have dis : Disjoint (s.filter (Middle b c)) (s.filter fun i => ¬ Middle b c i) :=
    disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have key := hq.joined hp dis
  rw [show s.filter (Middle b c) ∪ s.filter (fun i => ¬Middle b c i) = s by ext; simp; tauto] at key
  have ext : ∀ ⦃i j⦄, p i j →
      (i < b ∨ c < i) ∧ (j < b ∨ c < j) ∧ (i < b ∨ j < b) := by
    intro i j e
    obtain ⟨si,hi⟩ := mem_filter.mp (hp.left e)
    obtain ⟨sj,hj⟩ := mem_filter.mp (hp.right e)
    have := H _ si
    have := H _ sj
    have := hc.1 e
    unfold Middle at *
    omega
  have mid : ∀ ⦃i j⦄, q i j → Middle b c i ∧ Middle b c j :=
    fun _ _ e => ⟨(mem_filter.mp (hq.left e)).2,(mem_filter.mp (hq.right e)).2⟩
  apply tri_suff ab bc H key
  · rintro i j (e|e)
    · have := mid e; unfold Good Middle at *; omega
    · have := ext e; unfold Good; omega
  · rintro i j v w (e|e) (g|g) ij vw
    · exact (hd e g ij vw).elim
    · have := mid e; have := ext g; unfold Rise Middle at *; omega
    · have := ext e; have := mid g; unfold Rise Middle at *; omega
    · have := ext e; have := ext g; have := hc.2 e g ij vw; unfold Rise; omega

end

/-! ## Summing over choices of labels

The rank measured from the top runs from zero to the size minus one.
The two ranks of b and c encode all three interval sizes.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

variable {R : Type} [CommRing R]

theorem sum_above (s : Labels) (W : ℕ → R) :
    ∑ b ∈ s, W (above s b) = ∑ k ∈ range #s, W k := by
  have lt : ∀ i ∈ s, above s i < #s := by
    intro i hi
    apply card_lt_card
    exact ⟨filter_subset _ _,fun h => (lt_irrefl i) (mem_filter.mp (h hi)).2⟩
  have strict : ∀ i ∈ s, ∀ j ∈ s, i < j → above s j < above s i := by
    intro i _ j hj ij
    apply card_lt_card
    constructor
    · intro k hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, lt_trans ij (mem_filter.mp hk).2⟩
    · intro h
      exact lt_irrefl j (mem_filter.mp (h (mem_filter.mpr ⟨hj,ij⟩))).2
  have inj : Set.InjOn (above s) ↑s := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((strict i hi j hj h).ne he.symm).elim
    · exact h
    · exact ((strict j hj i hi h).ne he).elim
  have im : s.image (above s) = range #s := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (lt _ hi)
    · rw [card_range,card_image_of_injOn inj]
  rw [← im,sum_image inj]

def leftGap (s : Labels) (b : ℕ) := s.filter (· < b)
def rightGap (s : Labels) (b : ℕ) := s.filter (b < ·)

theorem gap_size (hb : b ∈ s) : #(leftGap s b) + 1 + above s b = #s := by
  have eq : insert b (leftGap s b) ∪ rightGap s b = s := by
    ext i
    simp only [mem_union,mem_insert,leftGap,rightGap,mem_filter]
    grind
  have dis : Disjoint (insert b (leftGap s b)) (rightGap s b) := by
    rw [disjoint_left]
    intro i hi hi'
    simp [leftGap,rightGap] at hi hi'
    rcases hi with h|h <;> omega
  exact (by rw [← card_insert_of_not_mem (show b ∉ leftGap s b by simp [leftGap]),
    show above s b = #(rightGap s b) from rfl,← card_union_of_disjoint dis,eq])

theorem gap_eq (hc : c ∈ rightGap s b) :
    let t := (s.erase b).erase c
    t.filter (fun i => ¬Middle b c i) = leftGap s b ∪ rightGap s c ∧
    #(t.filter (Middle b c)) + 1 + above s c = above s b ∧
    above (rightGap s b) c = above s c := by
  obtain ⟨hcs,bc⟩ := mem_filter.mp hc
  have eq : leftGap (rightGap s b) c = ((s.erase b).erase c).filter (Middle b c) := by
    ext i
    simp only [leftGap,rightGap,mem_filter,mem_erase,Middle]
    grind
  have high : above (rightGap s b) c = above s c := by
    unfold above
    congr 1; ext i
    simp only [rightGap,mem_filter]
    grind
  dsimp
  refine ⟨?_,?_,high⟩
  · ext i
    simp only [mem_union,leftGap,rightGap,mem_filter,mem_erase,Middle]
    grind
  · have := gap_size hc
    rw [eq,high] at this
    exact this

end

/-! ## Weight of a 3-cycle at the minimum

If u labels exceed c, the new statistic is u when u > 0. When u = 0
it is the number of labels above b. The unique middle reversal and the
outer block thus give an explicit weighted count for each choice of b,c.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

theorem tri_card (ab : a < b) (bc : b < c) (H : Space a b c s) :
    #(fam s (fun p => Avoid (join (tri a b c) p))) =
      #(fam (s.filter fun i => ¬ Middle b c i) (Cross b)) := by
  obtain ⟨q,eq⟩ := card_eq_one.mp (down_card (s.filter (Middle b c)))
  obtain ⟨hq,hd⟩ := mem_fam.mp (show q ∈ fam (s.filter (Middle b c)) Down by rw [eq]; simp)
  have dis : Disjoint (s.filter (Middle b c)) (s.filter fun i => ¬ Middle b c i) :=
    disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have un : s.filter (Middle b c) ∪ s.filter (fun i => ¬Middle b c i) = s := by ext; simp; tauto
  have same : fam s (fun p => Avoid (join (tri a b c) p)) =
      (fam (s.filter fun i => ¬ Middle b c i) (Cross b)).image (join q) := by
    ext p
    simp only [mem_image,mem_fam]
    constructor
    · rintro ⟨hp,h⟩
      obtain ⟨v,r,hv,dd,hr,hc,rfl⟩ := tri_decompose ab bc H hp h
      have mem := mem_fam.mpr ⟨hv,dd⟩
      rw [eq,mem_singleton] at mem
      subst v
      exact ⟨r,⟨hr,hc⟩,rfl⟩
    · rintro ⟨r,⟨hr,hc⟩,rfl⟩
      have h := hq.joined hr dis
      rw [un] at h
      exact ⟨h,tri_compose ab bc H hq hd hr hc⟩
  rw [same,card_image_of_injOn (join_inj dis hq)]

theorem tri_value (ab : a < b) (bc : b < c) (H : Space a b c t)
    (hp : Cover t p) (h : Avoid (join (tri a b c) p)) :
    slots ({a,b,c} ∪ t) (join (tri a b c) p) =
      if above t c = 0 then #(t.filter (Middle b c)) + 1 else above t c := by
  have R := tri_rise H hp h
  have ab' : join (tri a b c) p a b := .inl (.inl ⟨rfl,rfl⟩)
  have bc' : join (tri a b c) p b c := .inl (.inr (.inl ⟨rfl,rfl⟩))
  have ca' : join (tri a b c) p c a := .inl (.inr (.inr ⟨rfl,rfl⟩))
  split
  next emp =>
    have low : ∀ i ∈ t, i < c := by
      intro i hi
      have ne := H i hi
      have : ¬c < i := fun he => Finset.not_mem_empty i
        (card_eq_zero.mp emp ▸ (mem_filter.mpr ⟨hi,he⟩ : i ∈ t.filter (c < ·)))
      omega
    have eq : ({a,b,c} ∪ t : Labels).filter (Active (join (tri a b c) p)) =
        insert c (t.filter (Middle b c)) := by
      ext k
      simp only [mem_insert,mem_union,mem_singleton,mem_filter,Middle]
      constructor
      · rintro ⟨hk,act⟩
        have := act ab' bc' ab bc
        rcases hk with (rfl|rfl|rfl)|hk
        · omega
        · omega
        · exact .inl rfl
        · exact .inr ⟨hk,this.2,low _ hk⟩
      · intro h'
        have bk : b < k := by rcases h' with rfl|h' <;> omega
        refine ⟨by tauto,?_⟩
        rintro i j v w (e|e) (g|g) ij vw
        · unfold tri at *; omega
        · have := low j (hp.left g)
          have := low w (hp.right g)
          unfold tri at e; omega
        · have := H i (hp.left e)
          have := H v (hp.right e)
          have := tri_space ab bc H hp h e
          unfold tri at g; unfold Good at *; omega
        · have := R e g ij vw
          have := tri_space ab bc H hp h e
          have := low i (hp.left e)
          have := low v (hp.right e)
          unfold Rise Good at *; omega
    rw [slots,eq,card_insert_of_not_mem (by simp [Middle])]
  next non =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(t.filter (c < ·)) by unfold above at non; omega)
    obtain ⟨xt,cx⟩ := mem_filter.mp hx
    obtain ⟨y,xy⟩ := hp.out xt
    have eq : ({a,b,c} ∪ t : Labels).filter (Active (join (tri a b c) p)) =
        t.filter (c < ·) := by
      ext k
      simp only [mem_insert,mem_union,mem_singleton,mem_filter]
      constructor
      · rintro ⟨hk,act⟩
        have := act ca' (.inr xy) cx (H _ (hp.right xy)).1
        exact ⟨by rcases hk with (rfl|rfl|rfl)|hk <;> first | omega | assumption,this.1⟩
      · rintro ⟨hk,ck⟩
        refine ⟨.inr hk,?_⟩
        rintro i j v w (e|e) (g|g) ij vw
        · unfold tri at e; omega
        · unfold tri at e; omega
        · unfold tri at g; omega
        · have := R e g ij vw; unfold Rise at *; omega
    rw [slots,eq]; rfl

variable {R : Type} [CommRing R]

def wt (s : Labels) (W : ℕ → R) (p : Plot) := W (slots s p)
def mass (s : Labels) (W : ℕ → R) := ∑ p ∈ fam s Avoid, wt s W p
def piece (s : Labels) (W : ℕ → R) (q : Plot) :=
  ∑ p ∈ fam s (fun p => EdgeSub q p ∧ Avoid p), wt s W p

theorem peel_sum (W : ℕ → R) (d : Disjoint s t) (h : Cover s p) :
    piece (s ∪ t) W p =
    ∑ q ∈ fam t (fun q => Avoid (join p q)), wt (s ∪ t) W (join p q) := by
  unfold piece
  rw [prepend d h (fun q _ => Iff.rfl),sum_image (join_inj d h)]

theorem tri_weight (W : ℕ → R) (ha : ∀ i ∈ s, a < i)
    (hb : b ∈ s) (hc : c ∈ rightGap s b) :
    piece ({a} ∪ s) W (tri a b c) =
      (T (#s - 1 - above s b) (above s c) : R) *
      W (if above s c = 0 then above s b else above s c) := by
  have bc : b < c := (mem_filter.mp hc).2
  have cs := (mem_filter.mp hc).1
  have ab := ha b hb
  let t := (s.erase b).erase c
  have H : Space a b c t := by
    intro i hi
    simp [t] at hi
    exact ⟨ha i hi.2.2,hi.2.1,hi.1⟩
  have dis : Disjoint ({a,b,c} : Labels) t := by
    rw [disjoint_left]
    intro i hi ht
    have := H _ ht
    simp at hi; omega
  have eq : ({a} ∪ s : Labels) = {a,b,c} ∪ t := by
    ext i; simp [t]; grind
  have eqc : above t c = above s c := by
    unfold above; congr 1
    ext i; simp [t]; grind
  obtain ⟨outer,nmid,_⟩ := gap_eq hc
  have gap := gap_size hb
  have const : ∀ p ∈ fam t (fun p => Avoid (join (tri a b c) p)),
      wt ({a,b,c} ∪ t) W (join (tri a b c) p) =
        W (if above s c = 0 then above s b else above s c) := by
    intro p hp
    obtain ⟨cov,av⟩ := mem_fam.mp hp
    rw [wt,tri_value ab bc H cov av,eqc]
    by_cases em : above s c = 0
    · rw [if_pos em,if_pos em]
      congr 1; unfold t; omega
    · rw [if_neg em,if_neg em]
  rw [eq,peel_sum W dis (tri_ok ab bc),sum_congr rfl const,sum_const,nsmul_eq_mul,
    tri_card ab bc H]
  unfold t
  rw [outer]
  have sep : Separated b (leftGap s b) (rightGap s c) :=
    ⟨fun _ h => (mem_filter.mp h).2,fun _ h => (lt_trans bc (mem_filter.mp h).2).le⟩
  rw [show #s - 1 - above s b = #(leftGap s b) by omega,
    show above s c = #(rightGap s c) from rfl,← cross_count sep,Int.cast_natCast]

end

/-! ## Weight of a fixed point or a transposition

For a remaining plot of statistic M, the possible new statistics are
1 through M+1. There is one correction for the fully decreasing plot
when b is largest. It combines with the contribution of the fixed point.
The choice of the cycle containing the minimum partitions the whole class.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

variable {R : Type} [CommRing R]

theorem fixed_weight (W : ℕ → R) (ha : ∀ i ∈ s, a < i) (hn : s.Nonempty) :
    piece ({a} ∪ s) W (single a) = W #s := by
  have d : Disjoint ({a} : Labels) s :=
    disjoint_singleton_left.mpr (fun h => lt_irrefl a (ha a h))
  have same : fam s (fun q => Avoid (join (single a) q)) = fam s Down := by
    ext q; simp only [mem_fam]
    exact and_congr_right fun h => slots_fixed ha h
  rw [peel_sum W d (single_ok a),same]
  obtain ⟨q,eq⟩ := card_eq_one.mp (down_card s)
  have hq := mem_fam.mp (show q ∈ fam s Down by rw [eq]; simp)
  rw [eq,sum_singleton,wt,fixed_value ha hq.1 hq.2 hn]

def child (W : ℕ → R) (k m : ℕ) : R :=
  if k = 0 then W (m+1) else if k ≤ m then W k else 0

def diff (W : ℕ → R) (n k : ℕ) : R :=
  if k = 0 then W (n+2) - W (n+1) else 0

theorem pair_weight (W : ℕ → R) (ha : ∀ i ∈ s, a < i) (hb : b ∈ s) :
    piece ({a} ∪ s) W (swapP a b) =
      mass (s.erase b) (child W (above s b)) + diff W (#s-1) (above s b) := by
  let t := s.erase b
  have ab := ha b hb
  have H : ∀ i ∈ t, a < i := fun i h => ha i (mem_erase.mp h).2
  have nb : b ∉ t := not_mem_erase _ _
  have d : Disjoint ({a,b} : Labels) t := by
    simp only [disjoint_insert_left,disjoint_singleton_left]
    exact ⟨fun h => lt_irrefl a (H a h),nb⟩
  have E : above t b = above s b := by
    unfold above
    congr 1; ext i; simp [t]; omega
  have sz : #t = #s-1 := card_erase_of_mem hb
  have same : ({a} ∪ s : Labels) = {a,b} ∪ t := by ext; simp [t]; grind
  have valid : fam t (fun q => Avoid (join (swapP a b) q)) =
      (fam t Avoid).filter (fun q => above t b ≤ slots t q) := by
    ext q
    simp only [mem_filter,mem_fam]
    rw [and_assoc]
    exact and_congr_right fun h => by rw [swap_test nb H h,active_iff h nb]
  have down : (fam t Avoid).filter Down = fam t Down := by
    ext q; simp only [mem_filter,mem_fam]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,fun _ _ _ _ _ _ e f _ ij _ vw _ => h.2 e f ij vw⟩,h.2⟩⟩
  have corr : diff W (#s-1) (above s b) =
      ∑ q ∈ fam t Avoid, if Down q then diff W #t (above t b) else 0 := by
    rw [← sum_filter,down,sum_const,down_card,one_smul,sz,E]
  rw [same,peel_sum W d (swap_ok a b),valid,sum_filter,corr,mass,← E,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have cov := (mem_fam.mp hq).1
  by_cases eq : above t b = 0
  · have act := (active_iff cov nb).mpr (show above t b ≤ slots t q by omega)
    rw [if_pos (show above t b ≤ slots t q by omega),wt, pair_value ab H cov nb act,wt]
    by_cases hd : Down q
    · simp [eq,hd,child,diff,down_slots hd,t]
    · simp [eq,hd,child,t]
  · by_cases ok : above t b ≤ slots t q
    · rw [if_pos ok,wt,pair_value ab H cov nb ((active_iff cov nb).mpr ok)]
      simp only [wt,child,if_neg eq,diff,ite_self,add_zero]
      exact (if_pos ok).symm
    · simp only [if_neg ok,wt,child,diff,if_neg eq,ite_self,add_zero]
      exact (if_neg ok).symm

def takePart (p : Plot) (w : R) (q : Plot) : R := if EdgeSub q p then w else 0

theorem piece_as_sum (s : Labels) (W : ℕ → R) (q : Plot) :
    piece s W q = ∑ p ∈ fam s Avoid, takePart p (wt s W p) q := by
  have eq : fam s (fun p => EdgeSub q p ∧ Avoid p) = (fam s Avoid).filter (EdgeSub q) := by
    ext p; simp only [mem_filter,mem_fam]; tauto
  rw [piece,eq,sum_filter]; rfl

theorem choose_cycle (w : R) (ha : ∀ i ∈ s, a < i) (hp : Cover ({a} ∪ s) p) :
    w = takePart p w (single a) + ∑ b ∈ s,
      (takePart p w (swapP a b) + ∑ c ∈ rightGap s b, takePart p w (tri a b c)) := by
  have lo : ∀ i ∈ ({a} : Labels) ∪ s, a ≤ i := by
    intro i hi; simp at hi; rcases hi with rfl|h
    · exact le_rfl
    · exact (ha i h).le
  have mem : ∀ i j, p j i → a < i → i ∈ s := by
    intro i j e ai
    have := hp.right e; simp at this; exact this.resolve_left ai.ne'
  have zero : ∀ i ∈ s, ¬p a i →
      takePart p w (swapP a i) + ∑ j ∈ rightGap s i, takePart p w (tri a i j) = 0 := by
    intro i _ h
    have h1 : ¬EdgeSub (swapP a i) p := fun e => h (e (.inl ⟨rfl,rfl⟩))
    have h2 : ∀ j, ¬EdgeSub (tri a i j) p := fun _ e => h (e (.inl ⟨rfl,rfl⟩))
    simp [takePart,h1,h2]
  have off : ∀ i, a < i → p a i → takePart p w (single a) = 0 := by
    intro i ai hi
    have ne : ¬EdgeSub (single a) p := fun e => ai.ne (hp.src (e ⟨rfl,rfl⟩) hi)
    simp [takePart,ne]
  rcases hp.first (a := a) (by simp) lo with aa|⟨i,ai,e⟩|⟨i,j,ai,ij,e⟩
  · have sub : EdgeSub (single a) p := by rintro x y ⟨rfl,rfl⟩; exact aa
    rw [sum_eq_zero (fun i hi => zero _ hi (fun h => (ha i hi).ne (hp.src aa h))),add_zero]
    exact (if_pos sub).symm
  · have hi : p a i := e (.inl ⟨rfl,rfl⟩)
    have ia : p i a := e (.inr ⟨rfl,rfl⟩)
    rw [off _ ai hi,zero_add,sum_eq_single_of_mem i (mem _ _ hi ai)]
    · rw [sum_eq_zero,add_zero]
      · exact (if_pos e).symm
      · intro j hj
        have ij := (mem_filter.mp hj).2
        have ne : ¬EdgeSub (tri a i j) p :=
          fun h => (lt_trans ai ij).ne (hp.src ia (h (.inr (.inl ⟨rfl,rfl⟩))))
        exact if_neg ne
    · exact fun j hj ne => zero j hj (fun h => ne (hp.src h hi))
  · have hi : p a i := e (.inl ⟨rfl,rfl⟩)
    have hj : p i j := e (.inr (.inl ⟨rfl,rfl⟩))
    have no : ¬EdgeSub (swapP a i) p :=
      fun h => (lt_trans ai ij).ne (hp.src (h (.inr ⟨rfl,rfl⟩)) hj)
    rw [off _ ai hi,zero_add,sum_eq_single_of_mem i (mem _ _ hi ai)]
    · rw [show takePart p w (swapP a i) = 0 from if_neg no,zero_add,
        sum_eq_single_of_mem j (show j ∈ rightGap s i from mem_filter.mpr ⟨mem _ _ hj (lt_trans ai ij),ij⟩)]
      · exact (if_pos e).symm
      · intro k _ ne
        have no' : ¬EdgeSub (tri a i k) p :=
          fun h => ne (hp.src (h (.inr (.inl ⟨rfl,rfl⟩))) hj)
        exact if_neg no'
    · exact fun k hk ne => zero k hk (fun h => ne (hp.src h hi))

theorem mass_split (W : ℕ → R) (ha : ∀ i ∈ s, a < i) :
    mass ({a} ∪ s) W = piece ({a} ∪ s) W (single a) +
      ∑ b ∈ s, (piece ({a} ∪ s) W (swapP a b) +
        ∑ c ∈ rightGap s b, piece ({a} ∪ s) W (tri a b c)) := by
  simp_rw [piece_as_sum]
  conv_rhs =>
    enter [2,2,b,2]
    rw [sum_comm]
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s := s),← sum_add_distrib]
  exact sum_congr rfl fun p hp => choose_cycle _ ha (mem_fam.mp hp).1

end

/-! ## Weighted recurrence and the Catalan substitution

The weighted sum depends only on the size of the label set. For the
weight W(m)=C^(m+1) with C=1+x²C², the sum over all pair insertions
multiplied by x² is W(m)-1. This eliminates the statistic from the count.
-/

section
variable {s t l u : Labels} {p q : Plot} {a b c d e f : ℕ}

variable {R : Type} [CommRing R]

def score (W : ℕ → R) (n : ℕ) := mass (range n) W

def roots (W : ℕ → R) (n : ℕ) :=
  ∑ j ∈ range (n+1), ∑ u ∈ range j,
    (T (n-j) u : R) * W (if u = 0 then j else u)

theorem small_mass (W : ℕ → R) (hn : #s ≤ 1) : mass s W = W #s := by
  have hd : ∀ p, Cover s p → Down p := by
    intro p hp i j v w e f ij _
    have hi := hp.left e
    have hj := hp.left f
    exact ij.ne (card_le_one.mp hn i hi j hj)
  have eq : fam s Avoid = fam s Down := by
    ext p; simp only [mem_fam]
    exact ⟨fun h => ⟨h.1,hd _ h.1⟩,fun h =>
      ⟨h.1,fun _ _ _ _ _ _ e f _ ij _ vw _ => h.2 e f ij vw⟩⟩
  obtain ⟨p,hp⟩ := card_eq_one.mp (down_card s)
  have d := (mem_fam.mp (show p ∈ fam s Down by rw [hp]; simp)).2
  rw [mass,eq,hp,sum_singleton,wt,down_slots d]

theorem mass_rec (W : ℕ → R) (n : ℕ) (sz : #s = n+2)
    (ih : ∀ t : Labels, #t = n → ∀ V : ℕ → R, mass t V = score V n) :
    mass s W = W (n+2) + (∑ k ∈ range (n+1), score (child W k) n) + roots W n := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  let a := s.min' hn
  let t := s.erase a
  have ha : a ∈ s := min'_mem _ _
  have low : ∀ i ∈ t, a < i := by
    intro i hi
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (s.min'_le _ h) ne.symm
  have ct : #t = n+1 := by unfold t; rw [card_erase_of_mem ha,sz]; omega
  have hn' : t.Nonempty := card_pos.mp (by omega)
  have eq : s = {a} ∪ t := by
    ext i
    by_cases h : i = a
    · subst i; simp [ha]
    · simp [t,h]
  let B := fun k => score (child W k) n + diff W n k +
    ∑ u ∈ range k, (T (n-k) u : R) * W (if u = 0 then k else u)
  have row : ∀ b ∈ t, piece ({a} ∪ t) W (swapP a b) +
      (∑ c ∈ rightGap t b, piece ({a} ∪ t) W (tri a b c)) = B (above t b) := by
    intro b hb
    have ht : #(t.erase b) = n := by rw [card_erase_of_mem hb,ct]; omega
    rw [pair_weight W low hb, ih _ ht,ct,Nat.add_sub_cancel]
    unfold B
    congr 1
    have hsum := sum_above (rightGap t b) (fun u =>
      (T (n - above t b) u : R) * W (if u = 0 then above t b else u))
    rw [show #(rightGap t b) = above t b from rfl] at hsum
    change _ = ∑ u ∈ range (above t b), (T (n-above t b) u : R) * W (if u = 0 then above t b else u)
    rw [← hsum]
    apply sum_congr rfl
    intro c hc
    rw [tri_weight W low hb hc,(gap_eq hc).2.2,ct,Nat.add_sub_cancel]
  rw [eq,mass_split W low,fixed_weight W low hn',sum_congr rfl row,sum_above,ct]
  unfold B roots
  rw [sum_add_distrib,sum_add_distrib]
  have cor : ∑ k ∈ range (n+1), diff W n k = W (n+2) - W (n+1) := by simp [diff]
  rw [cor]
  ring

theorem uniform {n : ℕ} (sz : #s = n) (W : ℕ → R) : mass s W = score W n := by
  induction n using Nat.strong_induction_on generalizing s W with
  | h n ih =>
    by_cases small : n ≤ 1
    · unfold score
      rw [small_mass W (show #s ≤ 1 by omega),small_mass W (by rw [card_range]; exact small),sz,card_range]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [Nat.add_comm 2 k] at sz ⊢
    have H : ∀ t : Labels, #t = k → ∀ V : ℕ → R, mass t V = score V k :=
      fun _ h V => ih k (by omega) h V
    unfold score
    rw [mass_rec W k sz H,mass_rec W k (card_range _) H]

theorem score_rec (W : ℕ → R) (n : ℕ) :
    score W (n+2) = W (n+2) + (∑ k ∈ range (n+1), score (child W k) n) + roots W n :=
  mass_rec W _ (card_range _) fun _ h V => uniform h V

def count (n : ℕ) := #(fam (range n) Avoid)
def powerWeight (C : R) (m : ℕ) := C^(m+1)

theorem kernel {x C : R} (hc : C = 1+x^2*C^2) (m : ℕ) :
    x^2 * (∑ k ∈ range (m+1), child (powerWeight C) k m) = C^(m+1) - 1 := by
  have eq : (∑ k ∈ range (m+1), child (powerWeight C) k m) =
      ∑ k ∈ range (m+1), C^(k+2) := by
    rw [sum_range_succ',sum_range_succ]
    simp only [child,powerWeight, Nat.succ_ne_zero, if_false,if_true]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [if_pos (show k+1 ≤ m from mem_range.mp hk)]
  rw [eq]
  clear eq
  induction m with
  | zero =>
    simp only [zero_add,sum_range_one,pow_one]
    linear_combination -hc
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    linear_combination -C^(m+1)*hc

theorem pair_kernel {x C : R} (hc : C = 1+x^2*C^2) (n : ℕ) :
    x^2 * (∑ k ∈ range (n+1), score (child (powerWeight C) k) n) =
      score (powerWeight C) n - (count n : R) := by
  unfold score mass count wt
  rw [sum_comm,mul_sum]
  have one : ∀ s : Finset Plot, (s.card : R) = ∑ _ ∈ s, (1 : R) := by simp
  rw [one,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have h : slots (range n) p ≤ n := by simpa using slots_le (range n) p
  have eq : (∑ k ∈ range (n+1), child (powerWeight C) k (slots (range n) p)) =
      ∑ k ∈ range (slots (range n) p + 1), child (powerWeight C) k (slots (range n) p) := by
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro k _ hk
    rw [mem_range] at hk
    rw [child,if_neg (by omega),if_neg (by omega)]
  rw [eq]
  exact kernel hc _

end

/-! ## Finite sums at arbitrary precision

All series manipulations are valid in any commutative ring where x is
nilpotent. gen_diag proves the triangular change of summation order.
Later we take the ring ℚ⟦X⟧ modulo X^N for every N.
-/

section
/- At each precision the variable is nilpotent. All sums below are finite. -/
variable {R : Type} [CommRing R] {α : Type}

def Limited (f : α → R) := (support f).Finite
def total (f : α → R) : R := ∑ᶠ a, f a

theorem combine {f g : α → R} (hf : Limited f) (hg : Limited g) :
    total (fun i => f i + g i) = total f + total g :=
  finsum_add_distrib hf hg

theorem scale {f : α → R} (hf : Limited f) (r : R) :
    total (fun i => r * f i) = r * total f :=
  (mul_finsum _ _ hf).symm

theorem Limited.of_left {f : α → R} (hf : Limited f) (g : α → R) :
    Limited (fun i => f i * g i) := by
  apply Set.Finite.subset hf
  intro i hi h
  exact hi (by simp [show f i = 0 from h])

def Nil (x : R) := ∃ n : ℕ, x^n = 0

theorem Nil.mul {x : R} (h : Nil x) (r : R) : Nil (x*r) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [mul_pow, hn, zero_mul]⟩

theorem Nil.limited {x : R} (h : Nil x) : Limited (fun n : ℕ => x^n) := by
  obtain ⟨n,hn⟩ := h
  apply (range n).finite_toSet.subset
  intro i hi
  change i ∈ range n
  rw [mem_range]
  by_contra! hi'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi'
  exact hi (by simp [pow_add,hn])

def geo (x : R) := total (fun m : ℕ => x^m)

theorem geo_eq {x : R} (h : Nil x) : geo x * (1-x) = 1 := by
  obtain ⟨n,hn⟩ := h
  have hs : support (fun k : ℕ => x^k) ⊆ ↑(range n) := by
    intro i hi
    change i ∈ range n
    rw [mem_range]
    by_contra! hi'
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi'
    exact hi (by simp [pow_add,hn])
  unfold geo total
  rw [finsum_eq_sum_of_support_subset _ hs, geom_sum_mul_neg,hn,sub_zero]

def gen (x : R) (f : ℕ → R) := total (fun n => x^n * f n)

variable {x : R}

theorem gen_eq (_h : Nil x) (f : ℕ → R) {N : ℕ} (hn : x^N = 0) :
    gen x f = ∑ n ∈ range N, x^n * f n := by
  apply finsum_eq_sum_of_support_subset
  intro n hi
  change n ∈ range N
  rw [mem_range]
  by_contra! le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  exact hi (by simp [pow_add,hn])

theorem gen_succ (h : Nil x) (f : ℕ → R) :
    gen x f = f 0 + x * gen x (fun n => f (n+1)) := by
  obtain ⟨n,hn⟩ := h
  have h : Nil x := ⟨_,hn⟩
  rw [gen_eq h f (show x^(n+1) = 0 by rw [pow_succ,hn,zero_mul]),gen_eq h _ hn,
    sum_range_succ', mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

theorem gen_add (h : Nil x) (f g : ℕ → R) :
    gen x (fun n => f n + g n) = gen x f + gen x g := by
  simp only [gen,mul_add]
  exact combine (h.limited.of_left f) (h.limited.of_left g)

theorem gen_scale (h : Nil x) (c : R) (f : ℕ → R) :
    gen x (fun n => c * f n) = c * gen x f := by
  simp only [gen,mul_left_comm (x^_ : R) c]
  exact scale (h.limited.of_left f) c

theorem gen_const (h : Nil x) (c : R) : gen x (fun _ => c) = geo x * c :=
  (finsum_mul _ c h.limited).symm

theorem gen_power (x y : R) (f : ℕ → R) :
    gen x (fun n => y^n * f n) = gen (x*y) f := by
  simp [gen,mul_pow,mul_assoc]

theorem gen_geom (x y : R) : gen x (fun n => y^n) = geo (x*y) := by
  simp [gen,geo,mul_pow]

def diag (F : ℕ → ℕ → R) (n : ℕ) := ∑ j ∈ range (n+1), F j (n-j)

theorem gen_diag (h : Nil x) (F : ℕ → ℕ → R) :
    gen x (diag F) = gen x (fun j => gen x (F j)) := by
  suffices ∀ (N : ℕ) (r : R), r*x^N = 0 → ∀ G : ℕ → ℕ → R,
      r * gen x (diag G) = r * gen x (fun j => gen x (G j)) by
    obtain ⟨n,hn⟩ := h
    simpa using this n 1 (by simp [hn]) F
  intro N
  induction N with
  | zero =>
    intro r hr G
    simp at hr
    simp [hr]
  | succ n ih =>
    intro r hr G
    let tail := fun i j => G (i+1) j
    have key : gen x (diag G) = gen x (G 0) + x * gen x (diag tail) := by
      have step : ∀ k, diag G (k+1) = G 0 (k+1) + diag tail k := by
        intro k
        rw [diag,sum_range_succ',add_comm]
        simp [diag,tail]
      rw [gen_succ h (diag G),gen_succ h (G 0)]
      simp_rw [step,gen_add h]
      have : diag G 0 = G 0 0 := by simp [diag]
      rw [this]; ring
    have h' := ih (r*x) (by rw [mul_assoc,←pow_succ',hr]) tail
    rw [key,gen_succ h (fun j => gen x (G j)),mul_add,mul_add r,←mul_assoc,←mul_assoc r x,h']

end

/-! ## Generating functions of blocks and roots

Summing T(m,n) with weights y^n gives the row recurrence. Summing the
rows with weights x^m gives block_eq. The root sum treats the case
with no high labels separately before substituting y=xC.
-/

section
variable {R : Type} [CommRing R] {x y C : R}

def rowT (y : R) (m : ℕ) := gen y (fun n => (T m n : R))
def block (x y : R) := gen x (rowT y)

theorem row_init (h : Nil y) : rowT y 0 = 1 ∧ rowT y 1 = 1+y := by
  constructor
  · rw [rowT,gen_succ h]
    simp only [T,Int.cast_one,Int.cast_zero,gen_const h,mul_zero,add_zero]
  · rw [rowT,gen_succ h,gen_succ h (fun n => (T 1 (n+1) : R))]
    simp [T,gen_const h]

theorem row_rec (h : Nil y) (m : ℕ) :
    rowT y (m+2) = 2*y*rowT y (m+1) + (1-y^2)*rowT y m + y := by
  let remn := fun n : ℕ => if n = 0 then (1 : R) else (-1:R) * T m (n-1)
  have er : gen y remn = 1 + y * ((-1:R)*rowT y m) := by
    rw [gen_succ h]
    simp only [remn,Nat.succ_ne_zero,if_false,if_true,Nat.add_sub_cancel,rowT,gen_scale h (-1:R) (fun n => (T m n : R))]
  have es : ∀ n, (T (m+2) (n+1) : R) =
      (2:R) * T (m+1) n + (T m (n+1) : R) + remn n := by
    intro n
    rw [T]
    unfold remn
    split <;> push_cast <;> ring
  have em : rowT y m = 1 + y * gen y (fun n => (T m (n+1) : R)) := by
    rw [rowT,gen_succ h,T,Int.cast_one]
  rw [rowT,gen_succ h,T,Int.cast_one]
  simp_rw [es,gen_add h,gen_scale h (2:R) (fun n => (T (m+1) n : R)),er]
  change 1 + y * (2 * rowT y (m+1) + _ + _) = _
  linear_combination -em

theorem block_eq (hx : Nil x) (hy : Nil y) :
    ((1-x*y)^2-x^2)*block x y = 1+x-x*y+x^2*y*geo x := by
  let S := gen x (fun m => rowT y (m+1))
  have one : block x y = 1 + x*S := by rw [block,gen_succ hx,(row_init hy).1]
  have two : S = (1+y) + x*(2*y*S + (1-y^2)*block x y + geo x * y) := by
    conv_lhs => unfold S; rw [gen_succ hx,(row_init hy).2]
    simp_rw [show ∀ m, rowT y (m+1+1) =
      2*y*rowT y (m+1)+(1-y^2)*rowT y m+y from row_rec hy,
      gen_add hx,gen_scale hx (2*y) (fun m => rowT y (m+1)),gen_scale hx (1-y^2) (rowT y),gen_const hx]
    rfl
  linear_combination (1-2*x*y)*one + x*two

theorem sum_prefix (h : Nil x) (f : ℕ → R) :
    gen x (fun n => ∑ i ∈ range n, f i) = x * geo x * gen x f := by
  rw [gen_succ h]
  have key := gen_diag h (fun i _ => f i)
  simp only [diag,gen_const h] at key
  rw [sum_range_zero,zero_add,mul_assoc,←gen_scale h _ f,←key]
  rfl

theorem column (hx : Nil x) (C : R) (m : ℕ) :
    gen x (fun j => ∑ u ∈ range j, (T m u : R) * powerWeight C (if u = 0 then j else u)) =
      x*(C^2*geo (x*C) + C*geo x*(rowT (x*C) m-1)) := by
  let g := fun v => (T m (v+1) : R) * C^(v+2)
  have inner : ∀ k, (∑ u ∈ range (k+1), (T m u : R) *
        powerWeight C (if u = 0 then k+1 else u)) =
      C^2 * C^k + ∑ v ∈ range k, g v := by
    intro k
    rw [sum_range_succ',add_comm]
    simp only [T,Int.cast_one,powerWeight,one_mul,if_true,Nat.succ_ne_zero,if_false,g]
    rw [show C^(k+1+1) = C^2*C^k by ring]
  have eg : x * gen x g = C * (rowT (x*C) m - 1) := by
    have fg : g = fun v => C^2*(C^v*(T m (v+1) : R)) := by
      funext v; unfold g; ring
    rw [fg,gen_scale hx,gen_power x C (fun v => (T m (v+1) : R)),rowT,gen_succ (hx.mul C) (fun n => (T m n : R)),T,Int.cast_one]
    ring
  rw [gen_succ hx,sum_range_zero,zero_add]
  simp_rw [inner,gen_add hx,gen_scale hx (C^2) (fun n => C^n),gen_geom,sum_prefix hx g]
  linear_combination x * geo x * eg

theorem roots_eval (hx : Nil x) (C : R) :
    gen x (roots (powerWeight C)) =
      x * (C^2*geo x*geo (x*C) + C*geo x*(block x (x*C) - geo x)) := by
  let F := fun m j => ∑ u ∈ range j, (T m u : R) *
        powerWeight C (if u = 0 then j else u)
  have eq : roots (powerWeight C) = diag F := by
    funext n
    rw [diag,← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have : n-(n-i) = i := by have := mem_range.mp hi; omega
    simp only [F,this,Nat.add_sub_cancel]
  rw [eq,gen_diag hx]
  have col : ∀ m, gen x (F m) = x*(C^2*geo (x*C) + C*geo x*(rowT (x*C) m-1)) := column hx C
  simp_rw [col,sub_eq_add_neg]
  rw [gen_scale hx,gen_add hx,gen_const hx,gen_scale hx,gen_add hx,gen_const hx,block]
  ring

end

/-! ## Elimination and polynomial identity

The pair kernel leaves the desired unweighted count. The final
polynomial calculation uses only identities in the commutative ring,
without dividing by x at finite precision.
-/

section
variable {R : Type} [CommRing R] {x C : R}

theorem gen_two (h : Nil x) (f : ℕ → R) :
    gen x f = f 0 + x * f 1 + x^2 * gen x (fun n => f (n+2)) := by
  rw [gen_succ h f,gen_succ h (fun i => f (i+1))]
  ring

theorem gen_counts (hx : Nil x) (hc : C = 1+x^2*C^2) :
    gen x (fun n => (count n : R)) = C*geo (x*C) +
      x^3*(C^2*geo x*geo (x*C)+C*geo x*(block x (x*C)-geo x)) := by
  let W := powerWeight C
  have point : ∀ n, x^2*score W (n+2) + (count n : R) =
      x^2*W (n+2) + score W n + x^2*roots W n := by
    intro n
    rw [score_rec,mul_add,mul_add,pair_kernel hc n]
    ring
  have series := congrArg (gen x) (funext point)
  simp only [gen_add hx,gen_scale hx (x^2) (fun n => score W (n+2)),
    gen_scale hx (x^2) (fun n => W (n+2)),gen_scale hx (x^2) (roots W)] at series
  have init : ∀ n, n ≤ 1 → score W n = W n := by
    intro n h
    rw [score,small_mass W (by rw [card_range]; exact h),card_range]
  have eq : gen x (fun n => (count n : R)) = gen x W + x^2*gen x (roots W) := by
    rw [gen_two hx W]
    rw [gen_two hx (score W),init 0 (by decide),init 1 (by decide)] at series
    linear_combination series
  have geom : gen x W = C*geo (x*C) := by
    have f : W = fun n => C*C^n := by funext n; exact pow_succ' C n
    rw [f,gen_scale hx,gen_geom]
  rw [eq,geom,roots_eval hx C]
  ring

def num (x D : R) := 1+3*x-2*x^2-7*x^3 - (1+x+2*x^2-3*x^3)*D
def den (x D : R) := 2*x*(1-x)^2*D

theorem square (hc : C = 1+x^2*C^2) : (1-2*x^2*C)^2 = 1-4*x^2 := by
  linear_combination -4*x^2*hc

theorem identity (hx : Nil x) (hc : C = 1+x^2*C^2) :
    den x (1-2*x^2*C) * gen x (fun n => (count n : R)) = num x (1-2*x^2*C) := by
  let A := geo x
  let E := geo (x*C)
  let G := block x (x*C)
  let D := 1-2*x^2*C
  let U := 1-x
  let V := 1-x*C
  let K := (1-x*(x*C))^2-x^2
  let B := U*(1+x-x^2*C)+x^3*C
  have ha : A*U = 1 := geo_eq hx
  have he : E*V = 1 := geo_eq (hx.mul C)
  have hk : C*K = D := by
    unfold K D
    linear_combination (1-x^2*C)*hc
  have hb : D*(U*G-1) = C*B-D := by
    have hg : K*G = 1+x-x*(x*C)+x^2*(x*C)*A := block_eq hx (hx.mul C)
    rw [← hk]
    unfold B
    linear_combination C*U*hg + x^3*C^2*ha
  have ht : U^2*(C*E+x^3*(C^2*A*E+C*A*(G-A))) =
      U^2*C*E + x^3*(C^2*U*E + C*(U*G-1)) := by
    linear_combination x^3*(C^2*U*E+C*U*G-C*(A*U+1))*ha
  have hp : 2*x*(D*(U^2*C + x^3*C^2*U)+x^3*C*V*(C*B-D)) = num x D * V := by
    unfold num B D U V
    linear_combination (4*x^6*C^2 - 2*x^5*C^2 - 6*x^5*C + 10*x^4*C - 4*x^3 - 4*x^2 + 2*x)*hc
  rw [gen_counts hx hc]
  change 2*x*U^2*D*(C*E+x^3*(C^2*A*E+C*A*(G-A))) = num x D
  suffices h : 2*x*U^2*D*(C*E+x^3*(C^2*A*E+C*A*(G-A)))*V = num x D*V by
    calc
      _ = 2*x*U^2*D*(C*E+x^3*(C^2*A*E+C*A*(G-A)))*V*E := by rw [mul_assoc _ V E,mul_comm V E,he,mul_one]
      _ = _ := by rw [h,mul_assoc,mul_comm V E,he,mul_one]
  linear_combination 2*x*D*V*ht + 2*x^4*C*V*hb + 2*x*D*(U^2*C+x^3*C^2*U)*he + hp

end

/-! ## Passage to formal power series

Construct C coefficient by coefficient and set D=1-2X²C. The two equations
for D characterize it uniquely. Applying the finite result modulo X^(m+1)
proves the identity at an arbitrary coefficient m.
-/

section
open PowerSeries
abbrev PS := PowerSeries ℚ

def catalanEven : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | n+2 => ∑ i ∈ (range (n+1)).attach, catalanEven i.1 * catalanEven (n-i.1)
termination_by n => n
decreasing_by
  all_goals
    have := mem_range.mp i.2
    omega

def cat : PS := PowerSeries.mk catalanEven

theorem cat_eq : cat = 1 + (X : PS)^2 * cat^2 := by
  apply PowerSeries.ext
  intro n
  rw [map_add,coeff_one,coeff_X_pow_mul',cat,coeff_mk]
  match n with
  | 0 => simp [catalanEven]
  | 1 => simp [catalanEven]
  | n+2 =>
    rw [if_neg (by omega),zero_add,if_pos (by omega),Nat.add_sub_cancel,
      pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff ℚ i (PowerSeries.mk catalanEven) * coeff ℚ j (PowerSeries.mk catalanEven)) n]
    simp only [coeff_mk]
    rw [catalanEven]
    exact Finset.sum_attach _ (fun i => catalanEven i * catalanEven (n-i))

def radical : PS := 1-2*X^2*cat

theorem radical_spec : constantCoeff ℚ radical = 1 ∧ radical^2 = 1-4*X^2 :=
  ⟨by simp [radical],square cat_eq⟩

theorem radical_unique (D : PS) (d0 : constantCoeff ℚ D = 1) (dsq : D^2 = 1-4*X^2) :
    D = radical := by
  have h : (D-radical)*(D+radical) = 0 := by
    rw [mul_comm,←sq_sub_sq,dsq,radical_spec.2,sub_self]
  have ne : D+radical ≠ 0 := by
    intro e
    have := congrArg (constantCoeff ℚ) e
    rw [map_add,d0,radical_spec.1,map_zero] at this
    norm_num at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ne)

def ogf (a : ℕ → ℕ) : PS := PowerSeries.mk fun n => (a n : ℚ)

theorem truncate_ogf (a : ℕ → ℕ) (N : ℕ) :
    let J := Ideal.span ({(X : PS)^N} : Set PS)
    let π := Ideal.Quotient.mk J
    π (ogf a) = gen (π X) (fun n => (a n : PS ⧸ J)) := by
  intro J π
  have nx : (π X)^N = 0 := by
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [gen_eq ⟨N,nx⟩ _ nx]
  have fp : (∑ n ∈ range N, (π X)^n * (a n : PS ⧸ J)) =
      π (∑ n ∈ range N, (X : PS)^n * PowerSeries.C ℚ (a n)) := by
    simp only [map_sum,map_mul,map_pow,map_natCast]
  rw [fp,Ideal.Quotient.eq]
  change _ ∈ Ideal.span ({(X : PS)^N} : Set PS)
  rw [Ideal.mem_span_singleton,X_pow_dvd_iff]
  intro m hm
  rw [map_sub,map_sum,ogf,coeff_mk,sum_eq_single_of_mem m (mem_range.mpr hm)]
  · rw [coeff_mul_C,coeff_X_pow_self,one_mul,sub_self]
  · intro n _ ne
    rw [coeff_mul_C,coeff_X_pow,if_neg ne.symm,zero_mul]

theorem series_identity :
    den X radical * ogf count = num X radical := by
  apply PowerSeries.ext
  intro m
  let J := Ideal.span ({(X : PS)^(m+1)} : Set PS)
  let π := Ideal.Quotient.mk J
  have nil : Nil (π X) := by
    refine ⟨m+1,?_⟩
    rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hc : π cat = 1 + (π X)^2 * (π cat)^2 := by
    simpa only [map_add,map_one,map_mul,map_pow] using congrArg π cat_eq
  have eq : π (den X radical * ogf count) = π (num X radical) := by
    rw [map_mul,show π (ogf count) = _ from truncate_ogf count (m+1)]
    simp only [num,den,radical,map_sub,map_pow,map_add,map_one,map_mul,map_ofNat]
    exact identity nil hc
  have dv : (X : PS)^(m+1) ∣ den X radical * ogf count - num X radical :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have := (X_pow_dvd_iff.mp dv) m (Nat.lt_succ_self _)
  rw [map_sub] at this
  exact sub_eq_zero.mp this

end

/-! ## The OEIS statement

Transfer the graph count back to ordinary permutations. The last theorem
also proves uniqueness of every coefficient after clearing denominators.
-/

section
open PowerSeries

theorem permutation_count (n : ℕ) : a403164 n = count n := by
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => No123 σ ∧ IncreasingCycles σ)
  have eq : S.image graph = fam (range n) Avoid := by
    ext p
    simp only [S,mem_image,mem_filter,mem_univ,true_and,mem_fam]
    constructor
    · rintro ⟨σ,⟨h,g⟩,rfl⟩
      exact ⟨graph_cover σ h g,(graph_avoid σ).mpr h⟩
    · rintro ⟨h,g⟩
      obtain ⟨σ,rfl⟩ := graph_exists h
      exact ⟨σ,⟨(graph_avoid σ).mp g,h.forward⟩,rfl⟩
  change #S = #(fam (range n) Avoid)
  rw [← eq,card_image_of_injective _ graph_inj]

theorem zero_term : a403164 0 = 1 := by
  have h := small_mass (s := range 0) (R := ℤ) (fun _ => 1) (by simp)
  simp [mass,wt] at h
  rw [permutation_count]
  exact h

theorem sqrt_exists_unique :
    ∃! D : PS, constantCoeff ℚ D = 1 ∧ D^2 = 1-4*X^2 :=
  ⟨radical,radical_spec,fun _ h => radical_unique _ h.1 h.2⟩

/-- The conjecture, with denominators cleared in ℚ⟦X⟧. -/
theorem A403164 (D : PS) (d0 : constantCoeff ℚ D = 1) (dsq : D^2 = 1-4*X^2) :
    2*X*(1-X)^2*D * PowerSeries.mk (fun n => (a403164 n : ℚ)) =
      1+3*X-2*X^2-7*X^3 - (1+X+2*X^2-3*X^3)*D := by
  rw [radical_unique D d0 dsq,funext permutation_count]
  exact series_identity

theorem denominator_ne (D : PS) (d0 : constantCoeff ℚ D = 1) :
    (2*X*(1-X)^2*D : PS) ≠ 0 := by
  have neD : D ≠ 0 := by
    intro h
    rw [h,map_zero] at d0
    exact zero_ne_one d0
  have ne1 : (1 - X : PS) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff ℚ) h
    simp at this
  have ne2 : (2 : PS) ≠ 0 := by
    intro h
    have := congrArg (constantCoeff ℚ) h
    rw [map_ofNat,map_zero] at this
    norm_num at this
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero ne2 X_ne_zero) (pow_ne_zero _ ne1)) neD

/-- In particular clearing the factor X loses no coefficient. -/
theorem A403164_iff (D F : PS) (d0 : constantCoeff ℚ D = 1) (dsq : D^2 = 1-4*X^2) :
    2*X*(1-X)^2*D * F = 1+3*X-2*X^2-7*X^3 - (1+X+2*X^2-3*X^3)*D ↔
      ∀ n, coeff ℚ n F = (a403164 n : ℚ) := by
  have ne := denominator_ne D d0
  rw [←A403164 D d0 dsq,mul_right_inj' ne]
  exact ⟨fun h n => by rw [h,coeff_mk],fun h => PowerSeries.ext fun n => by rw [h,coeff_mk]⟩

/-- The original quotient as written in the OEIS entry. Embed the series
in their fraction field so the division by X has its usual meaning. -/
theorem A403164_formula (D : PS) (d0 : constantCoeff ℚ D = 1) (dsq : D^2 = 1-4*X^2) :
    let ι := algebraMap PS (FractionRing PS)
    let x := ι X
    ι (PowerSeries.mk (fun n => (a403164 n : ℚ))) =
      ((1+3*x-2*x^2-7*x^3) / ι D - (1+x+2*x^2-3*x^3)) / (2*x*(1-x)^2) := by
  intro ι x
  have nz : ι (2*X*(1-X)^2*D) ≠ 0 := by
    intro h
    exact denominator_ne D d0 (IsFractionRing.injective PS (FractionRing PS)
      (h.trans (map_zero ι).symm))
  rw [map_mul] at nz
  have nd := right_ne_zero_of_mul nz
  have nx := left_ne_zero_of_mul nz
  simp only [map_mul,map_pow,map_sub,map_one,map_ofNat] at nx
  have main := congrArg ι (A403164 D d0 dsq)
  simp only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat] at main
  rw [eq_div_iff nx,eq_sub_iff_add_eq,eq_div_iff nd]
  unfold x
  linear_combination main

#print axioms Increasing123.zero_term
#print axioms Increasing123.sqrt_exists_unique
#print axioms Increasing123.A403164
#print axioms Increasing123.A403164_iff
#print axioms Increasing123.A403164_formula

end

end Increasing123
end
