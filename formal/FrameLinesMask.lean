import FrameLinesBase

/-! # The actual row and column degrees of the second-color tests -/

open Finset ExplicitRIP.Geometry
open scoped Classical

namespace ExplicitRIP.Frame
noncomputable section

variable {K S L ι Y₁ Y₂ : Type} {m : ℕ}
variable [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable [Fintype S] [Fintype L] [DecidableEq L] [DecidableEq Y₂]
variable {t a : K} {B : S → L → V K m → Mtx K m}
variable {c₁ : K → S → V K m → Y₁} {c₂ : L → V K m → Y₂}
variable {D₂ : S → L → K → V K m → V K m → Y₁ → Finset Y₂}
variable {M : Coord K m ι → S → S → Finset (L × L)}

/-- Every edge passes the test on the right. Projection onto the first
endpoint is injective on the edges counted in a single column. -/
theorem rightDegree_of_pass
    (hM : ∀ z s r e, e ∈ M z s r → secondPass t B c₁ c₂ D₂ a z s r e.2 e.1) :
    RightDegree M (secondDegree t B c₁ c₂ D₂ a) := by
  intro z s r σ
  apply Nat.cast_le.mpr
  unfold SignTest.degree Geometry.degree
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro e he
    obtain ⟨h,hσ⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _,s,?_⟩
    rw [← hσ]
    exact hM z s r e h
  · intro e he f hf h
    exact Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)

/-- The second endpoint is injective on the edges in a row. Its test uses
the same common label with the two frequencies interchanged. -/
theorem leftDegree_of_pass
    (hM : ∀ z s r e, e ∈ M z s r → secondPass t B c₁ c₂ D₂ a (swapCoord z) r s e.1 e.2) :
    LeftDegree M (fun z ↦ secondDegree t B c₁ c₂ D₂ a (swapCoord z)) := by
  intro z s r τ
  apply Nat.cast_le.mpr
  unfold SignTest.degree Geometry.degree
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro e he
    obtain ⟨h,hτ⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_univ _,r,?_⟩
    rw [← hτ]
    exact hM z s r e h
  · intro e he f hf h
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h

theorem jointMask_rightDegree (G : Coord K m ι → S → S → L → L → Prop) :
    RightDegree (jointMask (secondPass t B c₁ c₂ D₂ a) G) (secondDegree t B c₁ c₂ D₂ a) :=
  rightDegree_of_pass fun _ _ _ _ he ↦ (mem_filter.mp he).2.1

theorem jointMask_leftDegree (F : Coord K m ι → S → S → L → L → Prop) :
    LeftDegree (jointMask F (secondPass t B c₁ c₂ D₂ a))
      (fun z ↦ secondDegree t B c₁ c₂ D₂ a (swapCoord z)) :=
  leftDegree_of_pass fun _ _ _ _ he ↦ (mem_filter.mp he).2.2

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.jointMask_rightDegree
#print axioms ExplicitRIP.Frame.jointMask_leftDegree
