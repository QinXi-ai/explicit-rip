import PlanTests

/-! # Errors from inserting tests on the ordinary and mixed pairs -/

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

set_option maxHeartbeats 600000 in
theorem mixed_step :
    ‖(D).full (P.selE f a g s τ) (P.selZ f g a r σ) -
      (D).form (P.gate₁ a s g r σ) (P.selE f a g s τ) (P.selZ f g a r σ)‖ ≤ 3 * ε := by
  have h := d.sound_at a s τ g r σ ha
  refine (insert_first h (slot_pos E).le (δ_pos E).le (P.sel_active f a s τ hl _)
    (P.sel_active f g r σ hr _) (P.rect₁ g r σ a s τ)
    (P.controlledZ f g r σ a s τ ha) (fun _ _ hp ↦ hp.1)).trans ?_
  exact mul_le_mul_of_nonneg_left (charge_mono h.hT (P.sel_le f a s τ _) (P.sel_le f g r σ _))
    (by norm_num)

set_option maxHeartbeats 900000 in
theorem joint_step :
    ‖(D).full (P.selO f a g s τ) (P.selO f g a r σ) -
      (D).form (fun i w ↦ P.gate₂ a s τ g r σ i w ∧ P.gate₂ g r σ a s τ w i)
        (P.selO f a g s τ) (P.selO f g a r σ)‖ ≤ 6 * ε := by
  have h := d.sound_at a s τ g r σ ha
  have hc : charge (T E) (slot E) (δ E) (ColorPair j E)
      (P.selO f a g s τ) (P.selO f g a r σ) ≤ ε :=
    charge_mono h.hT (P.sel_le f a s τ _) (P.sel_le f g r σ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 6))
  refine insert_both (Q:=P.gate g r σ a s τ) h (slot_pos E).le (δ_pos E).le
    (P.sel_active f a s τ hl _) (P.sel_active f g r σ hr _) (P.rect₂ g r σ a s τ)
    ?_ (P.controlledO f g r σ a s τ ha) (fun _ _ hp ↦ hp.2) ?_ (fun _ _ hp ↦ hp.2)
  · rw [d.contact_swap]; exact P.rect₂ a s τ g r σ
  · rw [d.contact_swap]; exact P.controlledO f a s τ g r σ ((d.targets_symm a g).mp ha)

end Plan

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.mixed_step
#print axioms ExplicitRIP.RipSize.Data.Plan.joint_step
