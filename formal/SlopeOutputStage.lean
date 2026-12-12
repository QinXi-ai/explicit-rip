import SlopeOutputBounds

/-! # A uniform list bound for both tables after truncation -/

open Finset Filter

namespace ExplicitRIP.Slope
noncomputable section

/-- The input has n bits and the required output has t bits. The pair of
indices has cardinalities i and k. -/
def OutputBound (B J C : ℕ) : Prop :=
  ∀ (n t w i k : ℕ), n = w*(2^B*t) → J^4 ≤ t → 0 < w → blockFactor B ∣ w →
    i ≤ J^4 → k ≤ J^4 →
    ∀ (Ω R Y : Type) [Fintype Ω] [Fintype R] [Fintype Y] [DecidableEq Y],
      Fintype.card Ω = 2^n → Fintype.card R = i*k → Fintype.card Y = 2^t →
      ∃ f : R → Ω → Y, HitBound f (atom slopeInput n)
        ((Fintype.card Y : ℝ)^(1-3*targetLoss/2))
        ((C:ℝ) * ((w:ℝ)*k + i) + Fintype.card R * (1 / (J:ℝ)^3))

theorem StageBound.output {B : ℕ} {r : ℝ} (hB : StageBound B r)
    (hr : 1-targetLoss ≤ r) : ∃ C : ℕ, ∀ᶠ J : ℕ in atTop, OutputBound B J C := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨l, hl⟩ := eventually_atTop.mp hC
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 25600000, eventually_ge_atTop l,
    eventually_ge_atTop C] with J hJ hlJ hCJ
  have hj : 0 < J := by omega
  intro n t w i k hn ht hw hdiv hi hk Ω R Y _ _ _ _ hΩ hR hY
  subst n
  have ht' : J^4 ≤ 2^B*t := ht.trans (Nat.le_mul_of_pos_left t (by positivity))
  have hJ4 : J ≤ J^4 := by simpa using (Nat.pow_le_pow_right hj (show 1 ≤ 4 by decide))
  obtain ⟨m, s, _, hm, hm', _, stage⟩ :=
    hl (2^B*t) (hlJ.trans (hJ4.trans ht')) w hw hdiv Ω (Fin i) (Fin k) hΩ
      (by rw [Fintype.card_fin]; exact hi.trans ht')
      (by rw [Fintype.card_fin]; exact hk.trans ht')
  rw [Fintype.card_fin, Fintype.card_fin] at stage
  obtain ⟨htm, hmt⟩ := sampler_rounding hm hm'
  refine stage.remap (by rw [hR, Fintype.card_fin, Fintype.card_fin]) hY htm ?_
  rw [hY, Nat.cast_pow, Nat.cast_ofNat]
  exact sampler_lift hr hj (sampler_length_large hJ ht) htm (hmt.trans hCJ)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.StageBound.output
