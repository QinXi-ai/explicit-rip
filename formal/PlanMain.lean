import PlanMainBase
import FrameGroup

/-! # The summed main contribution for any certified plan -/

open Finset Real ExplicitRIP.Frame

namespace ExplicitRIP.RipSize.Data.Plan
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ}
variable {d : Data F ι c j E} {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)

lemma main_cost_nonneg (hc : 0 < c) (j : ℕ) :
    0 ≤ special c j + Q j * ordinary c j := by
  unfold special fullFactor ordinary ordinaryFactor ell
  positivity

variable [CharP F 2]

set_option maxHeartbeats 1600000 in
/-- The finite sampler and dimension hypotheses are provided by d.
All marks, lists and restrictions are those of P. -/
theorem commonMain_bound (hc : 0 < c) :
    (∑ g, ∑ a ∈ d.targets g, ‖P.commonMain f a g‖) ≤
      (special c j + Q j * ordinary c j) * energy (P.reduced f) := by
  have h := d.frame.mainTerms_bound d.classMatrices (targets:=d.targets)
    (fun g a ↦ d.targets_symm a g) (fun g a ↦ (d.mem_targets a g).mp)
    P.M P.C P.cov.width d.colors.first d.colors.second (by positivity) (by positivity)
    d.frequencies (alphabet_size j E) d.batchSum d.dir_in P.D₁ P.D₂
    P.good.coset P.good.cap₁ P.good.cap₂ d.admissible.second_cap
    (P.lifted_supported f) (P.lifted_inSeed f)
  simp only [Fintype.card_fin, d.hF, P.lifted_energy] at h
  exact h

/-- Absolute values are taken after the four sums over seeds. -/
theorem main_bound (hc : 0 < c) :
    (∑ g, ∑ a ∈ d.targets g, ‖∑ s, ∑ τ, ∑ r, ∑ σ, P.main f a s τ g r σ‖) ≤
      (special c j + Q j * ordinary c j) * energy f := by
  refine le_trans ?_ ((P.commonMain_bound f hc).trans
    (mul_le_mul_of_nonneg_left (P.energy_le f) (main_cost_nonneg hc j)))
  exact le_of_eq (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ ha ↦
    congrArg norm (P.commonMain_eq f ha).symm)

end
end ExplicitRIP.RipSize.Data.Plan

#print axioms ExplicitRIP.RipSize.Data.Plan.commonMain_bound
#print axioms ExplicitRIP.RipSize.Data.Plan.main_bound

