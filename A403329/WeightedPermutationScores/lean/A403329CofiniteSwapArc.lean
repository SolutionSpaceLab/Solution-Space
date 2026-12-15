import A403329CofiniteSwapGroup

/-! Closed circular arcs, the original concentration threshold, and (12). -/
noncomputable section
open Finset Real
namespace A403329Cofinite
variable {n : ℕ}

variable {θ : Fin n → ℝ} {ξ r W K u : ℝ} {h : ℕ} {w : Weight}

def arcSet (θ : Fin n → ℝ) (ξ r : ℝ) : Finset (Fin n) :=
  univ.filter fun i => arcDist (θ i-ξ) ≤ r

@[simp] theorem arc_mem {i : Fin n} : i ∈ arcSet θ ξ r ↔ arcDist (θ i-ξ) ≤ r := by
  simp [arcSet]

def misses (θ : Fin n → ℝ) (ξ r : ℝ) : ℕ := n - (arcSet θ ξ r).card

theorem misses_card (θ : Fin n → ℝ) (ξ r : ℝ) :
    (univ \ arcSet θ ξ r).card = misses θ ξ r := by
  rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin,misses]

theorem arc_mono (θ : Fin n → ℝ) (ξ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    arcSet θ ξ a ⊆ arcSet θ ξ b :=
  fun _ hi => arc_mem.mpr ((arc_mem.mp hi).trans hab)

theorem arc_triangle (x y z : ℝ) : arcDist (x-z) ≤ arcDist (x-y)+arcDist (y-z) := by
  apply (round_le (x-z) (round (x-y)+round (y-z))).trans
  rw [Int.cast_add,show x-z-((round (x-y):ℝ)+round (y-z)) =
    (x-y-round (x-y))+(y-z-round (y-z)) by ring]
  exact abs_add_le _ _

/-- The inner closed ball of radius W/(2n) misses at most n/(64h²) positions. -/
def Crowded (θ : Fin n → ℝ) (h : ℕ) (W ξ : ℝ) : Prop :=
  64*h^2*misses θ ξ (W/n/2) ≤ n

private theorem slot_counts {m g : ℕ} (hh : 0 < h) (hm : m ≤ n-g)
    (hc : 64*h^2*(n-g) ≤ n) :
    h*m ≤ g ∧ 16*h*((h+1)*m) ≤ n ∧ 64*(n-g) ≤ n := by
  have h₁ : 64 ≤ 64*h^2 := by
    have : 1 ≤ h^2 := Nat.one_le_pow 2 h hh
    omega
  have h₂ : h ≤ h^2 := by nlinarith
  have h₃ : 16*h*(h+1) ≤ 64*h^2 := by nlinarith
  have b := (Nat.mul_le_mul_right (n-g) h₁).trans hc
  have c := (Nat.mul_le_mul_right (n-g) (show 64*h ≤ 64*h^2 by omega)).trans hc
  rw [Nat.mul_assoc] at c
  refine ⟨?_,?_,b⟩
  · have := Nat.mul_le_mul_left h hm
    omega
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul h₃ hm).trans hc

theorem phi_concentrated (hw : StrictMono w) (hn : 2 ≤ n) (hh : 0 < h)
    (hk : 0 < K) (hk' : 2*K^16 ≤ h) (hW : 64*(h:ℝ) ≤ W)
    (hc : Crowded (angles w n u) h W ξ) :
    |phi w n (u*scale w n)| * (K^misses (angles w n u) ξ (W/n))^8 ≤ 1 := by
  let θ := angles w n u
  let G := arcSet θ ξ (W/n/2)
  let O := univ \ arcSet θ ξ (W/n)
  have hn' : (0:ℝ) < n := by positivity
  have hw' : 0 ≤ W := (by positivity : (0:ℝ) ≤ 64*h).trans hW
  have hs : G ⊆ arcSet θ ξ (W/n) := arc_mono _ _ (half_le_self (by positivity))
  have hcard : O.card = misses θ ξ (W/n) := misses_card _ _ _
  have hm : O.card ≤ n-G.card := by
    rw [hcard,misses]
    exact Nat.sub_le_sub_left (card_le_card hs) n
  obtain ⟨hg,ho,_⟩ := slot_counts hh hm hc
  change _ * (K^misses θ ξ (W/n))^8 ≤ _
  rw [← hcard]
  apply phi_groups hw hn hh hk hk' (fun i hi hj => (mem_sdiff.mp hi).2 (hs hj)) hg ho
  intro i hi j hj
  have ha := lt_of_not_ge (mt arc_mem.mpr (mem_sdiff.mp hi).2)
  have hb := arc_mem.mp hj
  have hd : W/n ≤ 2 * arcDist (θ i-θ j) := by linarith [arc_triangle (θ i) (θ j) ξ]
  rw [div_le_iff₀ hn'] at hd
  change _ ≤ (n:ℝ) * arcDist (θ i-θ j)
  linarith only [hd,hW]

/-- Same conclusion with the manuscript's integer choice of h. -/
theorem phi_formula12 (hw : StrictMono w) (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k)
    (hW : 64*(↑(16*k^16:ℕ):ℝ) ≤ W)
    (hc : Crowded (angles w n u) (16*k^16) W ξ) :
    |phi w n (u*scale w n)| * ((k:ℝ)^misses (angles w n u) ξ (W/n))^8 ≤ 1 := by
  apply phi_concentrated hw hn (by positivity) (by positivity) _ hW hc
  push_cast
  linarith [show (0:ℝ) ≤ (k:ℝ)^16 by positivity]

theorem crowded_cluster (hn : 64 ≤ n) (hh : 0 < h) (hw' : 0 ≤ W)
    (hc : Crowded (angles w n u) h W ξ) :
    Cluster w n (misses (angles w n u) ξ (W/n)) W u := by
  let θ := angles w n u
  let G := arcSet θ ξ (W/n)
  have hsub := arc_mono θ ξ (half_le_self (by positivity : 0 ≤ W/n))
  have hm : n-G.card ≤ n-(arcSet θ ξ (W/n/2)).card :=
    Nat.sub_le_sub_left (card_le_card hsub) n
  have hb := (slot_counts hh hm hc).2.2
  have hg : 2 ≤ G.card := by omega
  refine ⟨G.image Fin.val,?_,?_,?_,ξ,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr i.isLt
  · rwa [card_image_of_injective _ Fin.val_injective]
  · rw [card_image_of_injective _ Fin.val_injective]
    change n ≤ G.card + (n-G.card)
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨round (θ i-ξ),arc_mem.mp hi⟩

#print axioms phi_concentrated
#print axioms phi_formula12
#print axioms crowded_cluster
end A403329Cofinite
