import PlanBase
import FrameLinesCuts

/-! # One support-dependent choice of marks and masks for every term -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

variable (I : Supports F ι j E)

def cost (D₁ : List₁ F j E) (D₂ : List₂ F j E)
    (g : F) (r : FirstSeed j) (σ : SecondSeed j) (y : V F (m j E))
    (ap : F × V F (m j E)) :=
  ∑ s, ∑ τ, missedCost (T E) (slot E) (d.misses I D₁ D₂ ap.1 s τ g r σ)
    (lineSupport (ap.1 + g) (I ap.1 s τ)) (y,ap.2)

structure Plan where
  C : Candidates F j E
  Spt : Slices F j E
  D₁ : List₁ F j E
  D₂ : List₂ F j E
  cov : d.Covers I C Spt
  good : d.GoodLists I D₁ D₂
  M : ∀ g r σ y, Marks (Spt g r σ y) (d.targets g) g d.directions (b j)
      (firstAtom j E) (δ E) (d.cost I D₁ D₂ g r σ y)

def energy (f : Inputs F ι j E) := ∑ a, ∑ s, ∑ τ, signalEn (f a s τ)

namespace Plan

variable {d I} (P : d.Plan I) (f : Inputs F ι j E)
variable (g a : F) (r : FirstSeed j) (σ : SecondSeed j)

def reduced := keep (fun y x ↦ x ∈ P.Spt g r σ y) (f g r σ)
def selE := keep (Frame.specialKeep (P.M g) (P.C g) a r σ) (P.reduced f g r σ)
def selJ := keep (Frame.recordedKeep (P.M g) (P.C g) a r σ) (P.reduced f g r σ)
def selZ := keep (Frame.mixedKeep (P.M g) (P.C g) a r σ) (P.reduced f g r σ)
def selO := keep (Frame.ordinaryKeep (P.M g) (P.C g) a r σ) (P.reduced f g r σ)

def main (a : F) (s : FirstSeed j) (τ : SecondSeed j)
    (g : F) (r : FirstSeed j) (σ : SecondSeed j) :=
  (d.contact a s τ g r σ).main
    (firstLine d.firstColor (P.D₁ g) a s r σ)
    (firstLine d.firstColor (P.D₁ a) g r s τ)
    (fun i w ↦ secondLine d.firstColor d.colors.Z₂ (P.D₂ g) a s r σ τ i w ∧
      secondLine d.firstColor d.colors.Z₂ (P.D₂ a) g r s τ σ w i)
    (P.selE f a g s τ) (P.selJ f a g s τ) (P.selZ f a g s τ) (P.selO f a g s τ)
    (P.selE f g a r σ) (P.selJ f g a r σ) (P.selZ f g a r σ) (P.selO f g a r σ)

theorem reduced_supported : supported (P.Spt g r σ) (P.reduced f g r σ) := supported_mem _ _

theorem energy_le : energy (P.reduced f) ≤ energy f := by
  refine sum_le_sum fun a _ ↦ sum_le_sum fun s _ ↦ sum_le_sum fun τ _ ↦ keep_le _ _

end Plan

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.reduced_supported
#print axioms ExplicitRIP.RipSize.Data.Plan.energy_le
