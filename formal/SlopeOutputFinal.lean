import SlopeOutput
import SlopeIterate
import SlopeRates

/-! # The two list samplers at the first successful amplification length -/

open Filter

namespace ExplicitRIP.Slope

/-- Fixed maps for the two seed counts J² and J⁷. The source of the second map
may choose lists using any side information taking at most 2^n₀ values. -/
theorem sampler_rates_4459 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ n₀ : ℕ, J^5 ≤ n₀ → samplerM₂ 4459 ∣ n₀ →
        FirstSampler J n₀ (samplerM₁ 4459) C ∧
        SecondSampler J n₀ (samplerM₂ 4459) C :=
  sampler_rates 4459 (all_stages 4459) rate_4459

end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.sampler_rates_4459
