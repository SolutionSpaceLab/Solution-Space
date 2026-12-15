import A403329CofiniteCentralSize

/-! A consequence without high-frequency input. Every sufficiently large target has
a nearby score of superpolynomial multiplicity, for any prescribed relative tolerance. -/
noncomputable section
open Filter
namespace A403329Cofinite
variable {w : Weight} {R n : ℕ} {ε : ℝ}

theorem nearby_count (hw : StrictMono w) (R : ℕ) (hε : 0 < ε) :
    ∃ N ≥ 2, ∀ n ≥ N, ∀ d : ℕ, Central w R n d → ∃ u : ℕ,
      |(u:ℝ)-d| ≤ ε*d ∧ lower (radius R)*n.factorial/(2*scale w n) ≤ (mass w n u:ℝ) := by
  obtain ⟨a,ha,N,hN,he⟩ := relative_scale hw R
  obtain ⟨δ,hδ,hb⟩ := window_sites hw R
  let h := min δ (ε*a)
  obtain ⟨K,_,hk⟩ := hb h (lt_min hδ (mul_pos hε ha)) (min_le_left _ _)
  refine ⟨N+K,by omega,fun n hn d hd => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hL := scale_pos hw hn₂
  obtain ⟨ht,hs⟩ := hk n (by omega)
  have hm := central_argument hw hn₂ (d := (d:ℤ)) (R := R) (by simpa using hd)
  obtain ⟨k,hk',hp⟩ := good_site hw hn₂ ht _ (hs _ hm)
  let v := anchor w n - k
  have hv : lower (radius R)*n.factorial/(2*scale w n) ≤ (mass w n v:ℝ) := by
    have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hlow : lower (radius R)/2 ≤ scale w n * probZ w n (anchor w n-v) := by
      rw [show anchor w n-v = k by unfold v; omega]
      linarith only [hp,lower_pos R]
    rw [prob_mass,← mul_div_assoc,le_div_iff₀ hf] at hlow
    rw [div_le_iff₀ (by positivity)]
    linarith only [hlow]
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hv' : (0:ℝ) < mass w n v :=
    lt_of_lt_of_le (div_pos (mul_pos (lower_pos R) hf) (by positivity)) hv
  obtain ⟨x,hx,ex⟩ := mass_pos.mp (by exact_mod_cast hv' : 0 < mass w n v)
  have hv₀ : 0 ≤ v := ex ▸ nonneg hw hx
  refine ⟨v.toNat,?_,by rwa [Int.toNat_of_nonneg hv₀]⟩
  have hkm := (sites_mem _ _ _).mp hk'
  have heq : (v.toNat:ℝ)-d = -((k:ℝ)-↑(anchor w n-(d:ℤ))) := by
    rw [← Int.cast_natCast (R := ℝ),Int.toNat_of_nonneg hv₀]
    unfold v
    push_cast
    ring
  rw [heq,abs_neg]
  apply hkm.trans
  calc
    _ ≤ ε*a*scale w n := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he n (by omega) _ hd) hε.le

private theorem factorial_wins (hw : StrictMono w) (hr : Ratio w R) (p M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d u : ℕ, d ≤ 2*u →
      lower (radius R)*n.factorial/(2*scale w n) ≤ (mass w n u:ℝ) → M*d^p < mass w n u := by
  let A := 4 * (R:ℝ)
  let C := 2 * b w 1
  let K := 2 * (M:ℝ) * C ^ (p+1) + 1
  have hb := b_nonneg hw 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hk : 0 < K := by unfold K; positivity
  have h := (Real.summable_pow_div_factorial (A^(p+1))).tendsto_atTop_zero
  obtain ⟨l,hl⟩ := eventually_atTop.mp
    (h.eventually (eventually_lt_nhds (div_pos (lower_pos R) hk)))
  refine ⟨l+2,fun n hn d u hd hm => ?_⟩
  have hn₂ : 2 ≤ n := by omega
  have hs := scale_pos hw hn₂
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpos : (0:ℝ) < mass w n u :=
    lt_of_lt_of_le (div_pos (mul_pos (lower_pos R) hfac) (by positivity)) hm
  obtain ⟨x,hx,ex⟩ := mass_pos.mp (by exact_mod_cast hpos : 0 < mass w n u)
  have hco : (n:ℝ)^2 * b w (n-1) ≤ b w 1 * A^n := coarse hw hr hn₂
  have hu := (score_bound hw hx).trans hco
  rw [ex,Int.cast_natCast] at hu
  have hd' : (d:ℝ) ≤ C*A^n := by
    have : (d:ℝ) ≤ 2*u := by exact_mod_cast hd
    unfold C
    linarith only [hu,this]
  have hA : 0 ≤ A := by unfold A; positivity
  have he : scale w n ≤ C*A^n := by
    unfold C
    linarith only [(scale_bound hw hn₂).trans hco,mul_nonneg hb (pow_nonneg hA n)]
  have ht : (A^(p+1))^n / (n.factorial:ℝ) < lower (radius R)/K := hl n (by omega)
  rw [div_lt_div_iff₀ hfac hk] at ht
  suffices (M:ℝ) * d^p < (mass w n u:ℝ) by exact_mod_cast this
  apply lt_of_lt_of_le _ hm
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ (M:ℝ) * (C*A^n)^p * (2*(C*A^n)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _)
        (by positivity)) (by linarith only [he]) (by positivity) (by positivity)
    _ = (A^(p+1))^n * (2*(M:ℝ)* C^(p+1)) := by
      rw [← pow_mul, Nat.mul_comm (p+1) n, pow_mul, pow_succ, pow_succ]
      ring
    _ ≤ (A^(p+1))^n * K := mul_le_mul_of_nonneg_left (by unfold K; linarith) (by positivity)
    _ < _ := ht

theorem nearby_superpoly (hw : StrictMono w) (hr : Ratio w R) (hε : 0 < ε)
    (p M : ℕ) : ∃ F : ℕ, ∀ d : ℕ, F ≤ d → ∃ u : ℕ, |(u:ℝ)-d| ≤ ε*d ∧
      ∃ k, ∀ n, k ≤ n → M*d^p < mass w n u := by
  obtain ⟨N,hN,h⟩ := nearby_count hw R (lt_min hε (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨l,hl⟩ := factorial_wins hw hr p M
  refine ⟨threshold w R (N+l),fun d hd => ?_⟩
  obtain ⟨n,hn,hi⟩ := chain hw hr (by omega : 2 ≤ N+l) hd
  obtain ⟨u,hu,hm⟩ := h n (by omega) _ hi
  have hd' : d ≤ 2*u := by
    have hh := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    have : (d:ℝ) ≤ 2*u := by linarith only [(abs_le.mp hh).1]
    exact_mod_cast this
  exact ⟨u,hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)),
    n,fun k hk => lt_of_lt_of_le (hl n (by omega) _ _ hd' hm) (mass_mono w u hk)⟩

#print axioms nearby_count
#print axioms nearby_superpoly
end A403329Cofinite