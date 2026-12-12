import PlanCuts
import ClassInsert
import PlanSafe

/-! # The first and second tests are rectangular and have a joint cost certificate -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

namespace Plan

variable {d} {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F) (s : FirstSeed j) (τ : SecondSeed j)

abbrev gate₁ (a : F) (s : FirstSeed j) (g : F) (r : FirstSeed j) (σ : SecondSeed j) :=
  firstLine d.firstColor (P.D₁ g) a s r σ

abbrev gate₂ (a : F) (s : FirstSeed j) (τ : SecondSeed j) (g : F) (r : FirstSeed j)
    (σ : SecondSeed j) :=
  secondLine d.firstColor d.colors.Z₂ (P.D₂ g) a s r σ τ

abbrev gate (a : F) (s : FirstSeed j) (τ : SecondSeed j) (g : F) (r : FirstSeed j)
    (σ : SecondSeed j) (i w : Lines F (m j E)) :=
  P.gate₁ a s g r σ i w ∧ P.gate₂ a s τ g r σ i w

lemma rect₁ : (d.contact a s τ g r σ).rect (P.gate₁ a s g r σ) := by
  intro x y
  refine ⟨fun _ ↦ True,fun w ↦ x.1 ∈ P.D₁ g r σ a w.1 w.2,?_⟩
  intro i w hi _
  have he : d.firstColor a s i.1 = x.1 := congrArg Prod.fst hi
  simp only [gate₁,firstLine,he,true_and]

lemma rect₂ : (d.contact a s τ g r σ).rect (P.gate₂ a s τ g r σ) := by
  intro x y
  refine ⟨fun _ ↦ True,fun w ↦ x.2 ∈ P.D₂ g r σ a w.1 w.2 x.1,?_⟩
  intro i w hi _
  have he : d.firstColor a s i.1 = x.1 := congrArg Prod.fst hi
  have he' : d.colors.Z₂ τ i.1 = x.2 := congrArg Prod.snd hi
  simp only [gate₂,secondLine,he,he',true_and]

lemma controlledZ (ha : a ∈ d.targets g) :
    (d.contact a s τ g r σ).control (T E) (slot E) (δ E) (I a s τ) (I g r σ)
      (P.gate a s τ g r σ) (P.selZ f g a r σ) := P.safeZ f g r σ a ha s τ

lemma controlledO (ha : a ∈ d.targets g) :
    (d.contact a s τ g r σ).control (T E) (slot E) (δ E) (I a s τ) (I g r σ)
      (P.gate a s τ g r σ) (P.selO f g a r σ) := P.safeO f g r σ a ha s τ

lemma reduced_active (hg : active (I g r σ) (f g r σ)) :
    active (I g r σ) (P.reduced f g r σ) := hg.keep _

lemma sel_active (hg : active (I g r σ) (f g r σ)) (A : V F (m j E) → Plane F (m j E) → Prop) :
    active (I g r σ) (keep A (P.reduced f g r σ)) := (P.reduced_active f g r σ hg).keep _

end Plan

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.Plan.rect₁
#print axioms ExplicitRIP.RipSize.Data.Plan.rect₂
#print axioms ExplicitRIP.RipSize.Data.Plan.controlledZ
#print axioms ExplicitRIP.RipSize.Data.Plan.controlledO
