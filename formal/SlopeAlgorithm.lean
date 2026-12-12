import SlopeAlgorithmBudget
import SlopeAlgorithmField
import SlopeAlgorithmRates

/-! # Executable word samplers and their resource bounds

The two entry functions are `first` and `second`. Their guarantees are
uniform over any certified presentations, including the deterministic
library `canonical`. For fixed B, the stage lengths are computed by
rational arithmetic and the bounded search of `search_bound`. The
largest degrees are bounded by the input length, including the second
sampler with its longer input. No empirical source law is needed.
-/

open Filter

namespace ExplicitRIP.Slope.Algorithm

theorem rates_with_budget (B : ℕ) (hr : 1-targetLoss ≤ rate B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop, ∀ n₀ : ℕ,
      J^5 ≤ n₀ → samplerM₂ B ∣ n₀ →
      FirstWords B J n₀ C ∧ SecondWords B J n₀ C ∧
      Budget n₀ (2^B*(n₀/samplerM₁ B)) B ∧
      Budget (samplerB J*n₀) (2^B*(n₀/samplerM₂ B)) B := by
  obtain ⟨C,hC,h⟩ := rates B hr
  obtain ⟨L,hL⟩ := eventually_atTop.mp (budget B)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 1,eventually_ge_atTop L,
    eventually_ge_atTop (samplerM₂ B)] with J hJ hj hLJ hM
  intro n₀ hn hd
  obtain ⟨h₁,h₂⟩ := hJ n₀ hn hd
  have hdiv : samplerM₁ B ∣ samplerM₂ B := dvd_mul_right _ _
  have hm := Nat.le_of_dvd (samplerM₂_pos B) hdiv
  have hJ4 : J ≤ J^4 := by simpa using Nat.pow_le_pow_right hj (show 1 ≤ 4 by decide)
  have ha := (hLJ.trans hJ4).trans (sampler_length hn (samplerM₁_pos B) (hm.trans hM))
  have hb := (hLJ.trans hJ4).trans (sampler_length hn (samplerM₂_pos B) hM)
  have hp : 0 < 2^B := by positivity
  refine ⟨h₁,h₂,hL _ (ha.trans (Nat.le_mul_of_pos_left _ hp)) _ ?_,
    hL _ (hb.trans (Nat.le_mul_of_pos_left _ hp)) _ ?_⟩
  · rw [← mul_assoc,mul_comm (blockFactor B),← samplerM₁]
    exact Nat.mul_div_le _ _
  · rw [← mul_assoc,mul_comm (blockFactor B),← samplerM₁]
    have hs : 0 < samplerB J := Nat.mul_pos (by decide) hj
    exact (Nat.mul_le_mul_right _ hm).trans
      ((Nat.mul_div_le _ _).trans (Nat.le_mul_of_pos_left _ hs))

/-- A closed proof of the original sampler interface, using the same
executable arithmetic at every field degree in both maps. -/
theorem canonical_rates_4459 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ n₀ : ℕ, J^5 ≤ n₀ → samplerM₂ 4459 ∣ n₀ →
        FirstSampler J n₀ (samplerM₁ 4459) C ∧
        SecondSampler J n₀ (samplerM₂ 4459) C :=
  sampler_rates_4459 canonical canonical_valid

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.rates_with_budget
#print axioms ExplicitRIP.Slope.Algorithm.canonical_rates_4459
