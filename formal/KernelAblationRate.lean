import KernelLengths

/-! # Both ablation support bounds are exponentially smaller than the base sparsity -/

open Filter Topology

namespace ExplicitRIP.RipSize

def fixedColorK (j E : ℕ) := (T₀ j+1) * q E * T E
def sharedColumnK (j E : ℕ) := (T₀ j+1) * q E^2

namespace KernelRate

variable {j E : ℕ}

lemma fixed_le_shared (j E : ℕ) : fixedColorK j E ≤ sharedColumnK j E := by
  rw [fixedColorK,sharedColumnK,sq,← mul_assoc]
  apply Nat.mul_le_mul_left
  rw [T,q,d]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma shared_bound (hj : 0 < j) (he : minimum j ≤ E) :
    2^(75*E) * sharedColumnK j E ≤ baseK E := by
  have hh := overhead (D:=0) (Nat.zero_le j)
  have hw : allowance j ≤ E :=
    (Nat.le_mul_of_pos_left _ hj).trans ((small j).trans he)
  have hp : 0 < E := hj.trans_le ((minimum_ge j).trans he)
  have ht : T₀ j ≤ 2^E := by
    rw [T₀_bits]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ht' : T₀ j + 1 ≤ 2^(E+1) := by
    have hn : 1 ≤ 2^E := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega
  unfold sharedColumnK
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht')).trans ?_
  rw [q,d,← pow_mul,← pow_add,← pow_add,baseK]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma ablation_bounds (hj : 0 < j) (he : minimum j ≤ E) :
    2^(75*E) * fixedColorK j E ≤ baseK E ∧ 2^(75*E) * sharedColumnK j E ≤ baseK E :=
  ⟨(Nat.mul_le_mul_left _ (fixed_le_shared j E)).trans (shared_bound hj he),shared_bound hj he⟩

lemma ablation_le (a : Admissible j E) :
    fixedColorK j E ≤ baseK E ∧ sharedColumnK j E ≤ baseK E := by
  have hs := (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^(75*E))).trans
    (shared_bound a.pos a.size)
  exact ⟨(fixed_le_shared j E).trans hs,hs⟩

variable {α : Type*} {l : Filter α} {J V Z : α → ℕ}

private lemma ratio_zero (hv : Tendsto V l atTop)
    (hz : ∀ᶠ i in l, 2^(75*V i) * Z i ≤ baseK (V i)) :
    Tendsto (fun i ↦ (Z i:ℝ) / baseK (V i)) l (𝓝 0) := by
  have ht : Tendsto (fun i ↦ 75*V i) l atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left _ (by decide)) hv
  have hu := tendsto_inv_atTop_zero.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hz] with i hi
  have hb : 0 < (baseK (V i):ℝ) := by unfold baseK; positivity
  change (Z i:ℝ)/baseK (V i) ≤ ((2:ℝ)^(75*V i))⁻¹
  rw [← one_div,div_le_div_iff₀ hb (by positivity),one_mul,mul_comm]
  exact_mod_cast hi

/-- The two little-o statements hold simultaneously along every
admissible family whose level tends to infinity. -/
theorem ablation_limits (hj : Tendsto J l atTop)
    (he : ∀ᶠ i in l, minimum (J i) ≤ V i) :
    Tendsto (fun i ↦ (fixedColorK (J i) (V i):ℝ) / baseK (V i)) l (𝓝 0) ∧
    Tendsto (fun i ↦ (sharedColumnK (J i) (V i):ℝ) / baseK (V i)) l (𝓝 0) := by
  have hv := tendsto_atTop_mono' l (he.mono fun i hi ↦ (minimum_ge _).trans hi) hj
  have hb := ((hj.eventually (eventually_gt_atTop 0)).and he).mono
    fun _ hi ↦ ablation_bounds hi.1 hi.2
  exact ⟨ratio_zero hv (hb.mono fun _ hi ↦ hi.1),ratio_zero hv (hb.mono fun _ hi ↦ hi.2)⟩

end KernelRate
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.KernelRate.ablation_bounds
#print axioms ExplicitRIP.RipSize.KernelRate.ablation_le
#print axioms ExplicitRIP.RipSize.KernelRate.ablation_limits
