import AccessCostDimensions
import AccessCostFields
import AccessCostLimits
import RipAlgorithmSizes

/-! # Conditional access estimates at the selected dimensions

All bounds involving a running time take a charge inequality as a
hypothesis. The dimension conversions and the counts of sampler calls
do not depend on that hypothesis.
-/

open Filter Real

namespace ExplicitRIP.RipSize.Algorithm.Access

variable {D a j E M n : ℕ} {c : ℝ}

/-- Both schedules eventually call the sampler with admissible parameters. -/
theorem selected_sampler :
    ∀ᶠ x : ℕ in atTop,
      SamplerBudget 4459 (level x) (exponent multiplier x) ∧
      SamplerBudget 4459 (Slow.level x) (Slow.exponent multiplier x) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventual_sampler.and eventually_admissible)
  have hD : 0 < multiplier := Slope.samplerM₂_pos _
  filter_upwards [eventually_fit hD k,Slow.eventually_fit hD k] with x hf hg
  exact ⟨(hk _ hf.1).1 _ ((hk _ hf.1).2 _ hf.2.2.1 hf.2.2.2),
    (hk _ hg.1).1 _ ((hk _ hg.1).2 _ hg.2.2.1 hg.2.2.2)⟩

/-- A polynomial bound on the number of candidate-law pairs for the
reference sampler library. The cost per test is a separate quantity. -/
theorem SamplerBudget.reference_polynomial (h : SamplerBudget 4459 j E)
    (hm : 2^(2*d E) ≤ M) :
    bill cases (fun _ ↦ 0) (samplerCalls 4459 j E) ≤ 267552 * M^2 := by
  have he : (2^(d E))^4 = (2^(2*d E))^2 := by
    rw [← pow_mul,← pow_mul]
    congr 1
    omega
  refine h.reference_cases.trans ?_
  rw [he,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)

/-- A uniform implication for every nonnegative integer cost satisfying
the indicated inequality. The column version compares to its own row count. -/
theorem transfer (hD : 0 < D) (a : ℕ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      (∀ t : ℕ, t ≤ charge a (level x) (exponent D x) →
        (t:ℝ) ≤ (x:ℝ)^c ∧ (t:ℝ) ≤ (rows D x:ℝ)^c) ∧
      (∀ t : ℕ, t ≤ charge a (Slow.level x) (Slow.exponent D x) →
        (t:ℝ) ≤ log (x:ℝ)^(a+1) ∧ (t:ℝ) ≤ log (Slow.rows D x:ℝ)^(a+1)) := by
  filter_upwards [subpower hD a hc,polylog hD a] with x h₁ h₂
  constructor
  · exact fun _ ht ↦ ⟨(Nat.cast_le.mpr ht).trans h₁.1,(Nat.cast_le.mpr ht).trans h₁.2⟩
  · exact fun _ ht ↦ ⟨(Nat.cast_le.mpr ht).trans h₂.1,(Nat.cast_le.mpr ht).trans h₂.2⟩

/-- If setup is paid once and each sign costs at most d^a afterwards,
the total charge is bounded by the output size times a polylogarithm.
The main dimension rule supplies the first premise by taking c = 1. -/
theorem amortized (h : MainBounds a j E M 1) (hn : 0 < n) {t : ℕ}
    (ht : t ≤ charge a j E + M*n*(d E)^a) :
    (t:ℝ) ≤ M*(n:ℝ)*(1 + log (M:ℝ)^a) := by
  have hs : (charge a j E:ℝ) ≤ M := by simpa only [rpow_one] using h.total
  have hmn : (M:ℝ) ≤ M*(n:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right M hn
  have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) h.degree a
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_add,mul_one]
  exact add_le_add (hs.trans hmn) (mul_le_mul_of_nonneg_left hd (by positivity))

end ExplicitRIP.RipSize.Algorithm.Access

#print axioms ExplicitRIP.RipSize.Algorithm.Access.selected_sampler
#print axioms ExplicitRIP.RipSize.Algorithm.Access.SamplerBudget.reference_polynomial
#print axioms ExplicitRIP.RipSize.Algorithm.Access.transfer
#print axioms ExplicitRIP.RipSize.Algorithm.Access.amortized
