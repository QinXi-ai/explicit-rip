import PlanTests

/-! # Errors from the two restrictions to candidate lines -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

namespace Plan

variable {d} {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F) (s : FirstSeed j) (τ : SecondSeed j)

variable [CharP F 2]
variable (ha : a ∈ d.targets g) (hl : active (I a s τ) (f a s τ))
    (hr : active (I g r σ) (f g r σ))

local notation "D" => d.contact a s τ g r σ
local notation "ε" => charge (T E) (slot E) (δ E) (ColorPair j E) (f a s τ) (f g r σ)

include ha hl hr

theorem common_step :
    ‖(D).full (f a s τ) (f g r σ) - (D).full (P.reduced f a s τ) (P.reduced f g r σ)‖ ≤ 2 * ε := by
  refine restrict_pair (d.sound_at a s τ g r σ ha) _ _ hl hr
    (P.reduced_active f a s τ hl) (P.reduced_active f g r σ hr)
    (P.reduced_le f a s τ) (P.reduced_le f g r σ) ?_ (P.reduced_agree f g r σ a s τ ha)
  rw [d.contact_swap]
  exact P.reduced_agree f a s τ g r σ ((d.targets_symm a g).mp ha)

set_option maxHeartbeats 600000 in
theorem ordinary_step :
    ‖(D).full (P.selN f a g s τ) (P.selN f g a r σ) -
      (D).full (P.selO f a g s τ) (P.selO f g a r σ)‖ ≤ 2 * ε := by
  have h := d.sound_at a s τ g r σ ha
  have hc : charge (T E) (slot E) (δ E) (ColorPair j E)
      (P.selN f a g s τ) (P.selN f g a r σ) ≤ ε :=
    charge_mono h.hT (P.sel_le f a s τ _) (P.sel_le f g r σ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
  refine restrict_pair h _ _ (P.sel_active f a s τ hl _) (P.sel_active f g r σ hr _)
    (P.sel_active f a s τ hl _) (P.sel_active f g r σ hr _)
    (P.selO_le f a s τ g) (P.selO_le f g r σ a) ?_
    (P.ordinary_agree f g r σ a s τ ha)
  rw [d.contact_swap]
  exact P.ordinary_agree f a s τ g r σ ((d.targets_symm a g).mp ha)

end Plan

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.common_step
#print axioms ExplicitRIP.RipSize.Data.Plan.ordinary_step
