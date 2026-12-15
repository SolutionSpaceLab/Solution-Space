import A403329CofiniteGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace A403329Cofinite
open Filter Finset
open scoped Topology

/-- Integer-valued stable counts, used only in the finite case. -/
def IsStable (w : Weight) (μ : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N, mass w n d = μ d

theorem stable_exists {w : Weight} (hw : StrictMono w) :
    (∃ μ, IsStable w μ) ↔ ∀ d : ℕ, ∃ k, ∀ i, k ≤ i → (d:ℤ) < step w i := by
  rw [← finite_iff_steps hw]
  constructor
  · rintro ⟨μ,h⟩ d
    obtain ⟨N,hN⟩ := h d
    exact (finite_iff_constant _ _).mpr ⟨N,fun n hn => (hN n hn).trans (hN N le_rfl).symm⟩
  intro h
  choose k hk using fun d : ℕ => (finite_iff_constant _ _).mp (h d)
  exact ⟨fun d => mass w (k d) d,fun d => ⟨k d,hk d⟩⟩

theorem stable_window {w : Weight} {μ : ℕ → ℕ} (hw : StrictMono w) (hm : IsStable w μ)
    {d k : ℕ} (hk : 0 < k) (h : ∀ i ≥ k, (d:ℤ) < step w i) :
    ∀ u ≤ d, μ u = mass w k u := by
  intro u hu
  obtain ⟨N,hN⟩ := hm u
  exact (hN (max N k) (le_max_left _ _)).symm.trans
    (stable hw hk h (by omega) (le_max_right _ _))

def cum (μ : ℕ → ℕ) (d : ℕ) := ∑ u ∈ range (d+1), μ u
def peak (μ : ℕ → ℕ) (d : ℕ) := (range (d+1)).sup μ
def rightScale (t : ℕ → ℕ) (Y : ℕ → ℝ) (d : ℕ) : ℝ := t d * Y d / d

/-- In (27a), A d is j! V_t. The error at every u uses the same D_d. -/
structure Estimate27a (μ t : ℕ → ℕ) (A Y : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop where
  pos : ∀ᶠ d in atTop, 0 < A d ∧ 0 < Y d ∧ 0 < t d
  mono : ∀ᶠ d in atTop, Monotone (P d)
  cumulative : Tendsto (fun d => (cum μ d : ℝ) / A d / Y d) atTop (𝓝 1)
  endpoint : Tendsto (fun d => P d d / rightScale t Y d) atTop (𝓝 1)
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ u ≤ d,
    |(μ u : ℝ) / A d - P d u| ≤ ε * rightScale t Y d

variable {μ t : ℕ → ℕ} {A Y : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

theorem rightScale_pos (h : Estimate27a μ t A Y P) :
    ∀ᶠ d in atTop, 0 < A d ∧ 0 < Y d ∧ 0 < rightScale t Y d := by
  filter_upwards [h.pos,eventually_gt_atTop 0] with d hp hd
  obtain ⟨ha,hy,ht⟩ := hp
  exact ⟨ha,hy,by unfold rightScale; positivity⟩

theorem endpoint_control (h : Estimate27a μ t A Y P) {g : ℕ → ℕ}
    (hg : ∀ d, μ d ≤ g d ∧ ∃ u ≤ d, g d = μ u) :
    Tendsto (fun d => (g d:ℝ) / A d / rightScale t Y d) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/3 := by positivity
  filter_upwards [rightScale_pos h,h.mono,h.uniform _ he',
    Metric.tendsto_nhds.mp h.endpoint _ he'] with d hp hm hu ht
  obtain ⟨ha,_,hs⟩ := hp
  obtain ⟨hl,u,hud,heq⟩ := hg d
  have low := (abs_le.mp (hu d le_rfl)).1
  have high := (abs_le.mp (hu u hud)).2
  have hle : (μ d : ℝ) / A d ≤ g d / A d :=
    div_le_div_of_nonneg_right (by exact_mod_cast hl) ha.le
  have hge : (g d : ℝ) / A d ≤ P d d + ε/3 * rightScale t Y d := by
    rw [heq]
    linarith only [high,hm hud]
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hs, div_lt_iff₀ hs] at ht ⊢
  constructor <;> linarith only [ht,low,hle,hge,mul_pos he hs]

def Normal (μ t g : ℕ → ℕ) : Prop :=
  Tendsto (fun d : ℕ => (d:ℝ)*g d / ((t d:ℝ)*cum μ d)) atTop (𝓝 1)

theorem transfer (h : Estimate27a μ t A Y P) {g : ℕ → ℕ}
    (hg : ∀ d, μ d ≤ g d ∧ ∃ u ≤ d, g d = μ u) : Normal μ t g := by
  have ht := (endpoint_control h hg).div h.cumulative (by norm_num : (1:ℝ) ≠ 0)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [h.pos,eventually_gt_atTop 0] with d hp hd
  obtain ⟨ha,hy,hp⟩ := hp
  dsimp only [rightScale]
  by_cases hc : cum μ d = 0
  · simp [hc]
  have hc' : (cum μ d : ℝ) ≠ 0 := by exact_mod_cast hc
  field_simp
  ring

theorem peak_transfer (h : Estimate27a μ t A Y P) :
    Normal μ t μ ∧ Normal μ t (peak μ) := by
  constructor
  · exact transfer h (fun d => ⟨le_rfl,d,le_rfl,rfl⟩)
  apply transfer h
  intro d
  have hd : d ∈ range (d+1) := mem_range.mpr (by omega)
  obtain ⟨u,hu,e⟩ := exists_mem_eq_sup (range (d+1)) ⟨d,hd⟩ μ
  exact ⟨Finset.le_sup hd,u,Nat.le_of_lt_succ (mem_range.mp hu),e⟩

def LogNormal (μ g : ℕ → ℕ) (q : ℝ) : Prop :=
  Tendsto (fun d : ℕ => (d:ℝ)*g d / ((cum μ d:ℝ)*Real.log (Real.log d)))
    atTop (𝓝 (1/Real.log q))

theorem log_transfer (h : Estimate27a μ t A Y P) {q : ℝ}
    (ht : Tendsto (fun d : ℕ => (t d:ℝ)/Real.log (Real.log d)) atTop (𝓝 (1/Real.log q)))
    {g : ℕ → ℕ} (hg : Normal μ t g) : LogNormal μ g q := by
  have he := Tendsto.mul hg ht
  rw [one_mul] at he
  apply he.congr'
  filter_upwards [h.pos] with d hd
  have ht' : (t d : ℝ) ≠ 0 := by exact_mod_cast hd.2.2.ne'
  rw [div_mul_div_comm]
  rw [show (t d:ℝ)*cum μ d * Real.log (Real.log d) =
    cum μ d * Real.log (Real.log d) * (t d:ℝ) by ring, mul_div_mul_right _ _ ht']

theorem theoremB_of_27a
    (h : Estimate27a μ t A Y P) {q : ℝ}
    (ht : Tendsto (fun d : ℕ => (t d:ℝ)/Real.log (Real.log d)) atTop (𝓝 (1/Real.log q))) :
    LogNormal μ μ q ∧ LogNormal μ (peak μ) q :=
  ⟨log_transfer h ht (peak_transfer h).1,log_transfer h ht (peak_transfer h).2⟩

end A403329Cofinite
