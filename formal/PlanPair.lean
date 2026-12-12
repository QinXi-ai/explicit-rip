import PlanPairCuts
import PlanPairMasks
import PlanTotal

/-! # The total error for one ordered pair of actual classes -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

namespace Plan

variable {d} {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F) (s : FirstSeed j) (τ : SecondSeed j)

private lemma sum_dist {a b x y : ℂ} {u v : ℝ}
    (h : ‖a-x‖ ≤ u) (k : ‖b-y‖ ≤ v) : ‖a+b-(x+y)‖ ≤ u+v := by
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add h k)

lemma collect_errors {e : ℝ} {A B R X X' Y Y' N O O' : ℂ} (he : 0 ≤ e)
    (hA : ‖A-B‖ ≤ 2*e) (hb : B = R + X + Y + N)
    (hx : ‖X-X'‖ ≤ 3*e) (hy : ‖Y-Y'‖ ≤ 3*e)
    (ho : ‖N-O‖ ≤ 2*e) (hj : ‖O-O'‖ ≤ 6*e) :
    ‖A - (R + X' + Y' + O')‖ ≤ 32*e := by
  have hn := (norm_break N O O').trans (add_le_add ho hj)
  have hr : ‖R-R‖ ≤ (0:ℝ) := by simp
  rw [hb] at hA
  refine ((norm_break _ _ _).trans (add_le_add hA
    (sum_dist (sum_dist (sum_dist hr hx) hy) hn))).trans ?_
  linarith only [he]

variable [CharP F 2]
variable (ha : a ∈ d.targets g) (hl : active (I a s τ) (f a s τ))
    (hr : active (I g r σ) (f g r σ))

local notation "D" => d.contact a s τ g r σ
local notation "ε" => charge (T E) (slot E) (δ E) (ColorPair j E) (f a s τ) (f g r σ)

include ha hl hr

theorem other_step :
    ‖(D).full (P.selZ f a g s τ) (P.selE f g a r σ) -
      (D).form (fun i w ↦ P.gate₁ g r a s τ w i) (P.selZ f a g s τ) (P.selE f g a r σ)‖ ≤
      3 * ε := by
  rw [Contact.full,reverse_distance,d.contact_swap,charge_symm]
  exact P.mixed_step f a s τ g r σ ((d.targets_symm a g).mp ha) hr hl

set_option maxHeartbeats 1200000 in
theorem pair_step :
    ‖(D).full (f a s τ) (f g r σ) - P.main f a s τ g r σ‖ ≤ 32 * ε := by
  have he := charge_nonneg (T_pos E) (slot E) (δ E) (ColorPair j E) (f a s τ) (f g r σ)
  have h := full_decompose (D) (P.sel_split f a s τ g) (P.sel_split f g r σ a)
    (P.sel_normal f a s τ g) (P.sel_normal f g r σ a)
  exact collect_errors he (P.common_step f g r σ a s τ ha hl hr) h
    (P.mixed_step f g r σ a s τ ha hl hr) (P.other_step f g r σ a s τ ha hl hr)
    (P.ordinary_step f g r σ a s τ ha hl hr) (P.joint_step f g r σ a s τ ha hl hr)

omit ha hl hr in
theorem all_pairs (h : ∀ g r σ, active (I g r σ) (f g r σ)) : P.pair_bound f := by
  intro g a ha s τ r σ
  refine (P.pair_step f g r σ a s τ ha (h _ _ _) (h _ _ _)).trans_eq ?_
  rw [charge,← mul_assoc,← mul_assoc]

end Plan

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.collect_errors
#print axioms ExplicitRIP.RipSize.Data.Plan.other_step
#print axioms ExplicitRIP.RipSize.Data.Plan.pair_step
#print axioms ExplicitRIP.RipSize.Data.Plan.all_pairs
