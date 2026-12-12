import PlanData
import ClassRestrict

/-! # What is preserved when a pair of inputs is cut -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

namespace Plan

variable {d} {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F) (s : FirstSeed j) (τ : SecondSeed j)

def selN (g a : F) (r : FirstSeed j) (σ : SecondSeed j) :=
  keep (Frame.normalKeep (P.M g) (P.C g) a r σ) (P.reduced f g r σ)

lemma sel_split : P.selE f g a r σ + P.selN f g a r σ = P.reduced f g r σ :=
  keep_split _ _

lemma sel_normal : P.selJ f g a r σ + P.selZ f g a r σ = P.selN f g a r σ := by
  funext x
  let y := x.1.2.1
  let z := (x.1.1,x.1.2.2)
  by_cases h : a ∈ (P.M g r σ y).recorded z <;>
    by_cases h' : a ∈ (P.M g r σ y).exc (P.C g r σ y) z <;>
    simp only [selJ,selN,selZ,keep,Frame.recordedKeep,Frame.normalKeep,
      Frame.specialKeep,Frame.mixedKeep,unrecorded,Pi.add_apply] <;>
    simp [y,z] at h h' <;> simp [h,h']

lemma reduced_agree (ha : a ∈ d.targets g) :
    (d.contact a s τ g r σ).agree (T E) (I a s τ) (I g r σ) (f g r σ) (P.reduced f g r σ) := by
  intro i x hh
  have h := P.cov.heavy g r σ a ha s τ i (lineOf (a+g) x.1) hh
  have hx := P.cov.inside g r σ x.1.2.1 a (x.1.1,x.1.2.2) h
  exact (ite_eq_left hx).symm

lemma ordinary_agree (ha : a ∈ d.targets g) :
    (d.contact a s τ g r σ).agree (T E) (I a s τ) (I g r σ)
      (P.selN f g a r σ) (P.selO f g a r σ) := by
  intro i x hh
  have hx : (a,intercept (a+g) (x.1.1,x.1.2.2)) ∈ P.C g r σ x.1.2.1 :=
    P.cov.heavy g r σ a ha s τ i (lineOf (a+g) x.1) hh
  simp only [selN,selO,keep,Frame.normalKeep,Frame.specialKeep,Frame.ordinaryKeep,ordinaryOn,
    hx,and_true]
  by_cases h : a ∈ (P.M g r σ x.1.2.1).exc (P.C g r σ x.1.2.1) (x.1.1,x.1.2.2) <;> simp [h]

lemma selO_le : signalEn (P.selO f g a r σ) ≤ signalEn (P.selN f g a r σ) := by
  let H := fun (y : V F (m j E)) (x : Plane F (m j E)) ↦
    (a,intercept (a+g) x) ∈ P.C g r σ y
  have he : P.selO f g a r σ = keep H (P.selN f g a r σ) := by
    rw [selN,keep_keep,selO]
    congr 1
    funext y x
    exact propext and_comm
  rw [he]
  exact keep_le _ _

lemma reduced_le : signalEn (P.reduced f g r σ) ≤ signalEn (f g r σ) := keep_le _ _

lemma sel_le (A : V F (m j E) → Plane F (m j E) → Prop) :
    signalEn (keep A (P.reduced f g r σ)) ≤ signalEn (f g r σ) :=
  (keep_le _ _).trans (P.reduced_le f g r σ)

end Plan

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.sel_split
#print axioms ExplicitRIP.RipSize.Data.Plan.sel_normal
#print axioms ExplicitRIP.RipSize.Data.Plan.reduced_agree
#print axioms ExplicitRIP.RipSize.Data.Plan.ordinary_agree
#print axioms ExplicitRIP.RipSize.Data.Plan.selO_le
