import PlanData
import SignListMain

/-! # The four selections and six main terms on the common support -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.Frame
open scoped Classical

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ}
variable {d : Data F ι c j E} {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)

/-- The matrix chosen at each group, class and middle frequency. -/
abbrev classMatrices (d : Data F ι c j E) (a : F) (s : FirstSeed j) (τ : SecondSeed j) :=
  d.colors.matrix ∘ d.label a s τ

namespace Plan

def lifted (g : F) := d.frame.liftSignal d.u g (P.reduced f g)

lemma lifted_supported (g : F) : signalSupported (P.Spt g) (P.lifted f g) :=
  d.frame.liftSignal_supported d.u g (P.reduced_supported f g)

lemma lifted_inSeed (g : F) : signalInSeed (d.frame.P g) (P.lifted f g) :=
  d.frame.liftSignal_inSeed d.u g _

lemma lifted_energy : (∑ a, signalEnergy (P.lifted f a)) = energy (P.reduced f) :=
  sum_congr rfl fun a _ ↦ d.frame.liftSignal_energy d.u d.localBounds.orthogonal a _

def commonMain :=
  d.frame.mainTerms d.classMatrices
    (fun g a ↦ signalCut (specialKeep (P.M g) (P.C g) a) (P.lifted f g))
    (fun g a ↦ signalCut (recordedKeep (P.M g) (P.C g) a) (P.lifted f g))
    (fun g a ↦ signalCut (mixedKeep (P.M g) (P.C g) a) (P.lifted f g))
    (fun g a ↦ signalCut (ordinaryKeep (P.M g) (P.C g) a) (P.lifted f g))
    (fun g a ↦ firstPass (a+g) (d.classMatrices g) d.firstColor (P.D₁ g) a)
    (fun g a ↦ secondPass (a+g) (d.classMatrices g) d.firstColor d.colors.Z₂ (P.D₂ g) a)

set_option maxHeartbeats 1200000 in
/-- Each class restriction is applied at a point before the lift.
The common-coordinate theorem uses the very same four selections. -/
theorem commonMain_eq [CharP F 2] {a g : F} (ha : a ∈ d.targets g) :
    P.commonMain f a g = ∑ s, ∑ τ, ∑ r, ∑ σ, P.main f a s τ g r σ := by
  have h := d.frame.mainTerms_eq_contacts d.u d.colors.matrix d.label d.firstColor d.colors.Z₂
    P.D₁ P.D₂ (a:=a) (g:=g) (T₀:=(T E : ℝ)) (fun s τ r σ ↦ d.sound_at a s τ g r σ ha)
    (P.selE f) (P.selJ f) (P.selZ f) (P.selO f)
  have he (g a : F) : d.frame.liftSignal d.u g (P.selE f g a) =
      signalCut (specialKeep (P.M g) (P.C g) a) (P.lifted f g) :=
    d.frame.liftSignal_cut d.u g (P.reduced f g) _
  have hj (g a : F) : d.frame.liftSignal d.u g (P.selJ f g a) =
      signalCut (recordedKeep (P.M g) (P.C g) a) (P.lifted f g) :=
    d.frame.liftSignal_cut d.u g (P.reduced f g) _
  have hz (g a : F) : d.frame.liftSignal d.u g (P.selZ f g a) =
      signalCut (mixedKeep (P.M g) (P.C g) a) (P.lifted f g) :=
    d.frame.liftSignal_cut d.u g (P.reduced f g) _
  have ho (g a : F) : d.frame.liftSignal d.u g (P.selO f g a) =
      signalCut (ordinaryKeep (P.M g) (P.C g) a) (P.lifted f g) :=
    d.frame.liftSignal_cut d.u g (P.reduced f g) _
  simp only [he,hj,hz,ho] at h
  exact h

end Plan
end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.lifted_supported
#print axioms ExplicitRIP.RipSize.Data.Plan.lifted_energy
#print axioms ExplicitRIP.RipSize.Data.Plan.commonMain_eq

