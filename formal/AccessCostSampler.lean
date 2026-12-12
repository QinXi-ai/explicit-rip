import SlopeAlgorithm
import RipBudgetsInputs

/-! # Both sampler call lists on admissible dimensions -/

open Filter ExplicitRIP.Slope ExplicitRIP.Slope.Algorithm

namespace ExplicitRIP.RipSize.Algorithm.Access

def samplerCalls (B j E : ℕ) : List (ℕ × ℕ) :=
  calls (n₀ j E) (2^B*(n₀ j E/samplerM₁ B)) B ++
    calls (b j*n₀ j E) (2^B*(n₀ j E/samplerM₂ B)) B

structure SamplerBudget (B j E : ℕ) : Prop where
  fields : ∀ p ∈ samplerCalls B j E, 0 < p.1 ∧ p.1 ≤ d E
  setups : (samplerCalls B j E).length = 2*(1+5*B)
  arithmetic : ((samplerCalls B j E).map Prod.snd).sum ≤ 2*(2*d E+B*(8*d E+3))

variable {B j E : ℕ}

private lemma cost_mono {x y : ℕ} (B : ℕ) (h : x ≤ y) :
    2*x+B*(8*x+3) ≤ 2*y+B*(8*y+3) := by gcongr

theorem sampler_of_budgets (a : Admissible j E)
    (h₁ : Budget (n₀ j E) (2^B*(n₀ j E/samplerM₁ B)) B)
    (h₂ : Budget (b j*n₀ j E) (2^B*(n₀ j E/samplerM₂ B)) B) : SamplerBudget B j E := by
  have hb : 0 < b j := Nat.mul_pos (by decide) (batch_pos j)
  have ha : n₀ j E ≤ d E := (Nat.le_mul_of_pos_left _ hb).trans_eq a.d_eq
  refine ⟨?_,?_,?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact ⟨(h₁.fields _ h).1,(h₁.fields _ h).2.trans ha⟩
    · exact ⟨(h₂.fields _ h).1,(h₂.fields _ h).2.trans_eq a.d_eq⟩
  · rw [samplerCalls,List.length_append,setups,setups,two_mul]
  · rw [samplerCalls,List.map_append,List.sum_append,two_mul]
    exact Nat.add_le_add (h₁.work.trans (cost_mono _ ha)) (h₂.work.trans (cost_mono _ a.d_eq.le))

theorem eventual_sampler :
    ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, Admissible j E → SamplerBudget 4459 j E := by
  obtain ⟨_,_,hr⟩ := rates_with_budget 4459 rate_4459
  obtain ⟨L,hL⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop L] with j hj E a
  obtain ⟨_,_,h₁,h₂⟩ := hL (batch j) (hj.trans (batch_ge j)) (n₀ j E)
    a.input_size a.sampler_dvd
  exact sampler_of_budgets a h₁ h₂

theorem SamplerBudget.counts (h : SamplerBudget 4459 j E) :
    (samplerCalls 4459 j E).length = 44592 ∧
    ((samplerCalls 4459 j E).map Prod.snd).sum ≤ 71348*d E + 26754 := by
  refine ⟨h.setups,h.arithmetic.trans_eq ?_⟩
  ring

end ExplicitRIP.RipSize.Algorithm.Access

#print axioms ExplicitRIP.RipSize.Algorithm.Access.eventual_sampler
#print axioms ExplicitRIP.RipSize.Algorithm.Access.SamplerBudget.counts
