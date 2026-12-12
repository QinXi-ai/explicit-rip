import PlanListsEdges

/-! # Simultaneous choice of the lists for all classes and group pairs -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

/-- Every test is fixed from the original supports before the input
coefficients are chosen. Inactive group pairs can use empty lists. -/
theorem goodLists (I : Supports F ι j E) (hI : Small I) :
    ∃ D₁ D₂, d.GoodLists I D₁ D₂ := by
  have H (g r σ a) : ∃ J₁ J₂, a ∈ d.targets g → d.ListValid I g r σ a J₁ J₂ := by
    by_cases ha : a ∈ d.targets g
    · obtain ⟨J₁,J₂,h⟩ := d.listValid_exists I g r σ a hI ha
      exact ⟨J₁,J₂,fun _ ↦ h⟩
    · exact ⟨fun _ ↦ ∅,fun _ _ ↦ ∅,fun h ↦ (ha h).elim⟩
  choose J₁ J₂ hJ using H
  let D₁ : List₁ F j E := fun g r σ a y p ↦ J₁ g r σ a (y,p)
  let D₂ : List₂ F j E := fun g r σ a y p ↦ J₂ g r σ a (y,p)
  refine ⟨D₁,D₂,?_,?_,?_,?_⟩
  · intro g r σ y a ha p u hu
    exact (Valid.shift (hJ g r σ a ha) y p hu).1
  · exact fun g r σ y a ha p ↦ Valid.size₁ (hJ g r σ a ha) (y,p)
  · exact fun g r σ y a ha p x ↦ Valid.size₂ (hJ g r σ a ha) (y,p) x
  · exact fun g r σ a ha ↦ d.misses_bound I D₁ D₂ g r σ a (hJ g r σ a ha)

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.goodLists
