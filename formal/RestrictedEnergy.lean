import RestrictedFrequency

/-! # Pointwise and restricted energy bounds on a Fourier line -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sparse_vector_sum {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (f : ι → E) (S : Finset ι)
    (hf : ∀ i, i ∉ S → f i = 0) :
    ‖∑ i, a i • f i‖^2 ≤ (S.card : ℝ) * ∑ i, ‖f i‖^2 := by
  rw [← sum_subset (subset_univ S) (fun i _ hi ↦ show a i • f i = 0 by rw [hf i hi, smul_zero])]
  have hs : ‖∑ i ∈ S, a i • f i‖ ≤ ∑ i ∈ S, ‖f i‖ := by
    simpa only [norm_smul, ha, one_mul] using norm_sum_le S (fun i ↦ a i • f i)
  refine (pow_le_pow_left₀ (norm_nonneg _) hs _).trans ?_
  have ht := Walsh.power_sum_le S (fun i ↦ ‖f i‖) (fun _ _ ↦ norm_nonneg _) 1
  rw [pow_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg (fun i ↦ sq_nonneg ‖f i‖)) (by positivity))

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}

omit [DecidableEq K] in
theorem line_max_energy (t : K) (y X : V K m) (f : V K m → E) (S : Finset (V K m))
    (hf : ∀ w, w ∉ S → f w = 0) :
    ‖lineFourier t y f X‖^2 ≤
      ((S.card:ℝ) / Fintype.card (V K m)) * ∑ w, ‖f w‖^2 := by
  rw [lineFourier, norm_smul, mul_pow, ← norm_pow, normFactor_sq, norm_inv, Complex.norm_natCast]
  rw [div_eq_mul_inv, mul_comm (S.card : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sparse_vector_sum _ (fun _ ↦ norm_χ _) f S hf) (by positivity)

omit [DecidableEq K] in
lemma avg_energy_point (U : Submodule K (V K m)) (t : K) (y : V K m)
    (r : Freq U) (f : V K m → E) (w : V K m)
    (S : Finset U) (hf : ∀ u : U, u ∉ S → f (w+u) = 0)
    {R : ℝ} (hS : (S.card:ℝ) ≤ R) :
    ‖freqAverage U t y r f w‖^2 ≤
      ((Fintype.card U:ℝ)⁻¹)^2 * (R * ∑ u : U, ‖f (w+u)‖^2) := by
  rw [freqAverage, norm_smul, mul_pow, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (sparse_vector_sum _ (fun _ ↦ norm_χ _) (fun u : U ↦ f (w+u)) S hf).trans ?_
  exact mul_le_mul_of_nonneg_right hS (sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- A Fourier fiber has at most the maximum coset occupancy divided
by |U| times the entire energy, even for vector-valued signals. -/
theorem restricted_energy (ht : t ≠ 0) (U : Submodule K (V K m))
    (y : V K m) (r : Freq U) (f : V K m → E)
    (S : V K m → Finset U)
    (hf : ∀ w (u : U), u ∉ S w → f (w+u) = 0)
    {R : ℝ} (hS : ∀ w, ((S w).card:ℝ) ≤ R) :
    ∑ X with resFreq U X = r, ‖lineFourier t y f X‖^2 ≤
      (R / (Fintype.card U:ℝ)) * ∑ X, ‖lineFourier t y f X‖^2 := by
  have he : ∑ X with resFreq U X = r, ‖lineFourier t y f X‖^2 =
      ∑ w, ‖freqAverage U t y r f w‖^2 := by
    rw [← lineFourier_parseval ht y, sum_filter]
    refine sum_congr rfl fun X _ ↦ ?_
    rw [freqAverage_multiplier ht]
    split <;> simp
  have hshift : ∑ w, ∑ u : U, ‖f (w+u)‖^2 =
      (Fintype.card U : ℝ) * ∑ w, ‖f w‖^2 := by
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_congr rfl fun u _ ↦ Equiv.sum_comp (Equiv.addRight (u:V K m)) (fun w ↦ ‖f w‖^2)
  rw [he, lineFourier_parseval ht]
  refine (sum_le_sum fun w _ ↦ avg_energy_point U t y r f w (S w) (hf w) (hS w)).trans ?_
  rw [← mul_sum, ← mul_sum, hshift]
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact le_of_eq (by field_simp)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.sparse_vector_sum
#print axioms ExplicitRIP.Geometry.line_max_energy
#print axioms ExplicitRIP.Geometry.restricted_energy
