import A403329CofiniteCentralLayer
import A403329CofiniteCentralRegions

/-! Sum the concentrated layers of the outer band in the scaled z variable.
The exceptional integral, layer measures and pointwise bounds are explicit inputs. -/
noncomputable section
open MeasureTheory Finset Filter
namespace A403329Cofinite
variable {w : Weight} {R n : ℕ}

def outer (w : Weight) (n : ℕ) : Set ℝ :=
  Set.Ioc (scale w n/(2*B w n)) (scale w n/2)

abbrev outerVolume (w : Weight) (n : ℕ) := volume.restrict (outer w n)

instance (w : Weight) (n : ℕ) : IsFiniteMeasure (outerVolume w n) := by
  unfold outerVolume outer
  infer_instance

/-- The function g pays for the nonconcentrated frequencies, S m covers layer m.
Overlap of the S m is allowed. -/
def OuterLayers (w : Weight) (R : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A K M : ℝ, 0 < A ∧ 4 ≤ K ∧ 0 < M ∧
    ∃ N : ℕ, ∀ n ≥ N, Separated w n η →
    ∃ (g : ℝ → ℝ) (S : ℕ → Set ℝ),
      Integrable g (outerVolume w n) ∧ (∀ z ∈ outer w n, 0 ≤ g z) ∧
      (∫ z, g z ∂outerVolume w n) ≤ lower (radius R)/1024 ∧
      (∀ m ≤ n, MeasurableSet (S m) ∧
        (outerVolume w n).real (S m) ≤ A*(T w n/B w n)*K^m) ∧
      ∀ z ∈ outer w n, |phi w n z| ≤ g z ∨
        ∃ m ≤ n, z ∈ S m ∧ |phi w n z| * (K^m)^8 ≤ 1 ∧
          |phi w n z| * n ≤ M*((m:ℝ)+1)

private theorem layers_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hg' : 0 ≤ᵐ[μ] g)
    {A V K ε : ℝ} (hA : 0 < A) (hV : 0 < V) (hK : 4 ≤ K) (hε : 0 < ε)
    {S : ℕ → Set ℝ} (hs : ∀ m ≤ n, MeasurableSet (S m) ∧ μ.real (S m) ≤ A*V*K^m)
    (hc : ∀ᵐ z ∂μ, f z ≤ g z ∨ ∃ m ≤ n, z ∈ S m ∧ f z ≤ ε/(V*K^m*2^m)) :
    (∫ z, f z ∂μ) ≤ (∫ z, g z ∂μ) + A*ε*2 := by
  have hk : 0 < K := by linarith
  let d := fun m : ℕ => ε/(V*K^m*2^m)
  let F := fun m => (S m).indicator (fun _ => d m)
  have hi : ∀ m ∈ range (n+1), Integrable (F m) μ := by
    intro m hm
    exact (integrable_const _).indicator (hs m (Nat.lt_succ_iff.mp (mem_range.mp hm))).1
  have hn' (z : ℝ) (m : ℕ) : 0 ≤ F m z :=
    Set.indicator_nonneg (fun _ _ => by dsimp [d]; positivity) _
  have hb : f ≤ᵐ[μ] (fun z => g z + ∑ m ∈ range (n+1), F m z) := by
    filter_upwards [hc,hg'] with z hz hz'
    rcases hz with h|⟨m,hm,hz,h⟩
    · exact le_add_of_le_of_nonneg h (sum_nonneg fun i _ => hn' z i)
    apply le_add_of_nonneg_of_le hz'
    have he := single_le_sum (f := fun i => F i z) (fun i _ => hn' z i)
      (mem_range.mpr (Nat.lt_succ_of_le hm))
    have e : F m z = d m := Set.indicator_of_mem hz _
    exact h.trans (e.symm.le.trans he)
  apply (integral_mono_ae hf (show Integrable (fun z => g z + ∑ m ∈ range (n+1), F m z) μ
    from hg.add (integrable_finset_sum _ hi)) hb).trans
  rw [integral_add hg (integrable_finset_sum _ hi),integral_finset_sum _ hi]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ m ∈ range (n+1), A*ε*(1/2^m) := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm',hu⟩ := hs m (Nat.lt_succ_iff.mp (mem_range.mp hm))
      unfold F
      rw [integral_indicator_const _ hm',smul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hu (show 0 ≤ d m by unfold d; positivity)).trans_eq
      unfold d
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (layer_geometric _) (by positivity)

theorem far_of_layers (hw : StrictMono w) (h : OuterLayers w R) : FarEstimate w R := by
  intro η hη
  obtain ⟨A,K,M,hA,hK,hM,N,he⟩ := h η hη
  have hc := lower_pos R
  let ε := lower (radius R)/(2048*A)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨J,hJ⟩ := exists_nat_gt (M^3/ε^4)
  refine ⟨N+J+2,fun n hn hsep => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hsize : M^3 ≤ n*ε^4 := by
    rw [← div_le_iff₀ (by positivity)]
    exact hJ.le.trans (by exact_mod_cast (show J ≤ n by omega))
  obtain ⟨g,S,hg,hg',hsmall,hs,hcov⟩ := he n (by omega) hsep
  obtain ⟨hV,hv⟩ := aspect hw hn₂
  have hL := scale_pos hw hn₂
  have hB := B_unit hw hn₂
  have hband : scale w n/(2*B w n) ≤ scale w n/2 :=
    div_le_div_of_nonneg_left hL.le (by norm_num) (by linarith)
  rw [intervalIntegral.integral_of_le hband]
  have hi : Integrable (fun z => |phi w n z|) (outerVolume w n) :=
    (phi_continuous w n).abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ z ∂outerVolume w n, z ∈ outer w n := ae_restrict_mem measurableSet_Ioc
  apply le_trans (layers_integral hi hg (hae.mono hg') hA hV hK hε hs ?_)
  · have hε' : A*ε*2 = lower (radius R)/1024 := by unfold ε; field_simp; ring
    linarith only [hsmall,hε']
  filter_upwards [hae] with z hz
  rcases hcov z hz with hl|⟨m,hm,hz',h₁,h₂⟩
  · exact Or.inl hl
  exact Or.inr ⟨m,hm,hz',layer_interpolate m hK hM hV hv (abs_nonneg _) hε hsize h₁ h₂⟩

#print axioms far_of_layers
end A403329Cofinite