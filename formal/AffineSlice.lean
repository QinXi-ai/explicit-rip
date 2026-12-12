import Quadruples
import PFR.Main

/-!
# From additive energy to a dense affine slice

The external entropic PFR theorem is invoked as a theorem with a proof
in the upstream Lean project. No local hypothesis about PFR is needed.
-/

open Real Finset MeasureTheory ProbabilityTheory
open scoped Pointwise

namespace ExplicitRIP
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

section Uniform
variable [MeasurableSpace G] [MeasurableSingletonClass G]
variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
variable {X : Ω → G} {A : Finset G}

omit [AddCommGroup G] [DecidableEq G] in
lemma uniform_entropy (hX : Measurable X) (hu : IsUniform A X) :
    H[X] = log A.card := by
  simpa using hu.entropy_eq hX

lemma log_mass (c a : ℝ) (ha : 0 < a) :
    a^2 * negMulLog (c/(a*a)) = c*(2*log a)-c*log c := by
  by_cases hc : c = 0
  · simp [hc, negMulLog]
  unfold negMulLog
  rw [log_div hc (mul_pos ha ha).ne', log_mul ha.ne' ha.ne']
  field_simp
  ring

lemma self_distance (hA : A.Nonempty) (hX : Measurable X) (hu : IsUniform A X) :
    rdist X X = distance A := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  obtain ⟨Ω', mΩ', Y, Z, hp, hY, hZ, hi, hYX, hZX⟩ := independent_copies_two hX hX
  have hy : IsUniform A Y := hu.of_identDistrib hYX.symm .of_discrete
  have hz : IsUniform A Z := hu.of_identDistrib hZX.symm .of_discrete
  rw [← hYX.rdist_congr hZX, hi.rdist_eq hY hZ, uniform_entropy hY hy, uniform_entropy hZ hz]
  have he : (A.card : ℝ)^2 * H[Y - Z] =
      (A.card : ℝ)^2 * (2*log A.card) - ∑ s, count A s * log (count A s) := by
    rw [entropy_eq_sum, tsum_fintype, Finset.mul_sum]
    calc
      _ = ∑ s, (count A s * (2*log A.card) - count A s * log (count A s)) := by
        refine sum_congr rfl ?_
        intro s _
        rw [map_measureReal_apply (hY.sub hZ) (.singleton s),
            hy.measureReal_preimage_sub hY hz hZ hi]
        exact log_mass (count A s) _ ha
      _ = _ := by rw [sum_sub_distrib, ← sum_mul, sum_count]
  apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
  rw [cost_eq, cost]
  linarith only [he]

lemma large_intersection {Ω' : Type*} [MeasureSpace Ω']
    [IsProbabilityMeasure (ℙ : Measure Ω')] {Y : Ω' → G} {B L : Finset G}
    (hB : B.Nonempty) (hL : L.Nonempty)
    (hX : Measurable X) (hu : IsUniform B X)
    (hY : Measurable Y) (hy : IsUniform L Y)
    (hdr : rdist X Y + rdist X Y ≤ 11 * distance B) :
    ∃ z : G, let c : ℝ := (B ∩ (L + {z})).card
             0 < c ∧ log B.card + log L.card - 2*log c ≤ 11 * distance B := by
  obtain ⟨Ω₁, mΩ₁, U, V, hp₁, hU, hV, hi, hUX, hVY⟩ := independent_copies_two hX hY
  have hUu : IsUniform B U := hu.of_identDistrib hUX.symm .of_discrete
  have hVu : IsUniform L V := hy.of_identDistrib hVY.symm .of_discrete
  rw [← hUX.rdist_congr hVY, hi.rdist_eq hU hV,
      uniform_entropy hU hUu, uniform_entropy hV hVu] at hdr
  obtain ⟨z, hz⟩ := prob_ge_exp_neg_entropy' (μ := (ℙ : Measure Ω₁)) (U-V) (hU.sub hV)
  rw [hUu.measureReal_preimage_sub hU hVu hV hi] at hz
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hl' : 0 < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  have hd := mul_pos hb hl'
  rw [le_div_iff₀ hd] at hz
  have hc := (mul_pos (exp_pos _) hd).trans_le hz
  refine ⟨z, hc, ?_⟩
  have ht := log_le_log (mul_pos (exp_pos _) hd) hz
  rw [log_mul (exp_pos _).ne' hd.ne', log_exp, log_mul hb.ne' hl'.ne'] at ht
  change log B.card + log L.card - 2 * log ((B ∩ (L + {z})).card : ℝ) ≤ _
  linarith only [ht, hdr]

end Uniform

variable [Module (ZMod 2) G]

universe u

lemma same_law_PFR {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {T : Type*} [MeasureSpace T] [IsProbabilityMeasure (ℙ : Measure T)]
    {U : T → V} (hU : Measurable U) :
    ∃ H : Submodule (ZMod 2) V, ∃ Ω' : Type u, ∃ _ : MeasureSpace Ω', ∃ Y : Ω' → V,
    IsProbabilityMeasure (ℙ : Measure Ω') ∧ Measurable Y ∧ IsUniform H Y ∧
      rdist U Y + rdist U Y ≤ 11 * rdist U U := by
  let p : refPackage T T V := ⟨U, U, hU, hU, 1/9, by norm_num, by norm_num⟩
  obtain ⟨H, Ω', mΩ', Y, hp', hY, hv, hdr, -, -⟩ := entropic_PFR_conjecture p (by norm_num)
  exact ⟨H, Ω', mΩ', Y, hp', hY, hv, hdr⟩

/-- A large coset for one nonempty set via entropic PFR. -/
lemma uniform_slice (B : Finset G) (hB : B.Nonempty) :
    ∃ (H : Submodule (ZMod 2) G) (z : G),
      let L := (H : Set G).toFinite.toFinset
      let c : ℝ := (B ∩ (L + {z})).card
      0 < c ∧ log B.card + log L.card - 2*log c ≤ 11 * distance B := by
  let : MeasurableSpace G := ⊤
  have : MeasurableSingletonClass G := ⟨fun _ ↦ trivial⟩
  obtain ⟨Ω, mΩ, X, hp, hX, hu, -, -⟩ := exists_isUniform_measureSpace B hB
  obtain ⟨H, Ω', mΩ', Y, hp', hY, hv, hdr⟩ := same_law_PFR hX
  let L := (H : Set G).toFinite.toFinset
  have hl : (L : Set G) = (H : Set G) := Set.Finite.coe_toFinset _
  have hy : IsUniform L Y := by rw [hl]; exact hv
  have hL : L.Nonempty := by
    have h : (0 : G) ∈ (L : Set G) := by rw [hl]; exact H.zero_mem
    exact ⟨0, h⟩
  rw [self_distance hB hX hu] at hdr
  exact ⟨H, large_intersection hB hL hX hu hY hy hdr⟩

/-- Energy |A|³ / K implies a slice with squared overlap ≥ |A| |H| / K²³. -/
theorem affine_slice_sq (A : Finset G) (hA : A.Nonempty) (K : ℝ) (hK : 0 < K)
    (hen : (A.card : ℝ)^3 ≤ K * (A.addEnergy A : ℝ)) :
    ∃ (H : Submodule (ZMod 2) G) (z : G),
      let L := (H : Set G).toFinite.toFinset
      (A.card : ℝ) * L.card ≤ K^23 * ((A ∩ (L + {z})).card : ℝ)^2 := by
  rw [← energy_eq_addEnergy] at hen
  obtain ⟨s, hs, h⟩ := exists_fiber A hA K hK hen
  obtain ⟨H, z, hc, hd⟩ := uniform_slice (fiber A s) hs
  let L := (H : Set G).toFinite.toFinset
  have hL : L.Nonempty := by
    have hl : (L : Set G) = (H : Set G) := Set.Finite.coe_toFinset _
    have h0 : (0 : G) ∈ (L : Set G) := by rw [hl]; exact H.zero_mem
    exact ⟨0, h0⟩
  have hl : 0 < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have sub : fiber A s ∩ (L + {z}) ⊆ A ∩ (L + {z}) :=
    inter_subset_inter (inter_subset_left) (Subset.refl _)
  let c : ℝ := (fiber A s ∩ (L + {z})).card
  change 0 < c at hc
  change log (fiber A s).card + log L.card - 2 * log c ≤ _ at hd
  have hrad : (A.card : ℝ)*L.card ≤ K^23*c^2 := by
    apply (log_le_log_iff (mul_pos ha hl) (mul_pos (pow_pos hK 23) (pow_pos hc 2))).mp
    rw [log_mul ha.ne' hl.ne', log_mul (pow_ne_zero _ hK.ne') (pow_ne_zero _ hc.ne'),
        log_pow, log_pow]
    norm_num
    linarith only [h, hd]
  refine ⟨H, z, hrad.trans ?_⟩
  have hc' : c ≤ ((A ∩ (L + {z})).card : ℝ) := Nat.cast_le.mpr (card_le_card sub)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le hc' 2) (pow_pos hK 23).le

/-- The two simultaneous lower bounds used in Walsh inversion. -/
theorem affine_slice (A : Finset G) (hA : A.Nonempty) (K : ℝ) (hK : 0 < K)
    (hen : (A.card : ℝ)^3 ≤ K * (A.addEnergy A : ℝ)) :
    ∃ (H : Submodule (ZMod 2) G) (z : G),
      let L := (H : Set G).toFinite.toFinset
      max (A.card : ℝ) L.card ≤ K^23 * (A ∩ (L + {z})).card := by
  obtain ⟨H, z, hs⟩ := affine_slice_sq A hA K hK hen
  let L := (H : Set G).toFinite.toFinset
  have hL : L.Nonempty := by
    have hl : (L : Set G) = (H : Set G) := Set.Finite.coe_toFinset _
    have h0 : (0 : G) ∈ (L : Set G) := by rw [hl]; exact H.zero_mem
    exact ⟨0, h0⟩
  have hl : 0 < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  let c : ℝ := (A ∩ (L + {z})).card
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hcA : c ≤ A.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hcL : c ≤ L.card := by
    have hle : (A ∩ (L + {z})).card ≤ (L + {z}).card := card_le_card inter_subset_right
    rw [card_add_singleton] at hle
    exact Nat.cast_le.mpr hle
  change (A.card : ℝ) * L.card ≤ K^23 * c^2 at hs
  have hle (x : ℝ) (hx : c ≤ x) : K^23*c^2 ≤ K^23*c*x := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (mul_nonneg (pow_pos hK 23).le hc)
  refine ⟨H, z, max_le (le_of_mul_le_mul_right (hs.trans (hle _ hcL)) hl) ?_⟩
  apply le_of_mul_le_mul_right _ ha
  rw [mul_comm (L.card : ℝ)]
  exact hs.trans (hle _ hcA)

end
end ExplicitRIP

#print axioms ExplicitRIP.affine_slice_sq
#print axioms ExplicitRIP.affine_slice
