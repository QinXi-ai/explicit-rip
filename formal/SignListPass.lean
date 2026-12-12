import ClassContact
import FrameLinesBase

/-! # Line tests before and after the common change of coordinates -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Frame
open scoped Classical

namespace ExplicitRIP.Geometry
noncomputable section

variable {K Y ι κ : Type} {m : ℕ} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable [Fintype ι] [Fintype κ]

/-- The six retained terms of one class pair, all written in the same
orientation. The line predicate Q is supplied in reversed orientation. -/
def Contact.main (D : Contact K m ι κ Y) (P Q W : Lines K m → Lines K m → Prop)
    (E J Z O E' J' Z' O' : Signal K m ι κ) : ℂ :=
  D.full E E' + D.full E J' + D.full J E' +
  D.form P E Z' + D.form (fun i j ↦ Q j i) Z E' + D.form W O O'

end
end ExplicitRIP.Geometry

namespace ExplicitRIP.SignList
noncomputable section

variable {K X L Y₁ Y₂ ι : Type} {m : ℕ}
variable (c₁ : K → X → V K m → Y₁) (c₂ : L → V K m → Y₂)
variable (D₁ : X → L → K → V K m → V K m → Finset Y₁)
variable (D₂ : X → L → K → V K m → V K m → Y₁ → Finset Y₂)

def firstLine [DecidableEq Y₁] (a : K) (s r : X) (σ : L) (i j : Lines K m) : Prop :=
  c₁ a s i.1 ∈ D₁ r σ a j.1 j.2

def secondLine [DecidableEq Y₂] (a : K) (s r : X) (σ τ : L) (i j : Lines K m) : Prop :=
  c₂ τ i.1 ∈ D₂ r σ a j.1 j.2 (c₁ a s i.1)

variable [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (t : K) (A B : X → L → V K m → Mtx K m)

def physicalLine (s : X) (τ : L) (z : Coord K m ι) : Lines K m :=
  (z.2.1, rightIntercept t A s τ z)

variable [Fintype L]

/-- The mask in common coordinates induced by an arbitrary predicate
on the two physical lines. The left line uses the swapped frequency. -/
def physicalMask (P : X → L → X → L → Lines K m → Lines K m → Prop)
    (z : Coord K m ι) (s r : X) : Finset (L × L) :=
  univ.filter fun e ↦ P s e.1 r e.2 (physicalLine t A s e.1 (swapCoord z))
    (physicalLine t B r e.2 z)

theorem physicalMask_full :
    physicalMask (ι := ι) t A B (fun _ _ _ _ _ _ ↦ True) = fun _ _ _ ↦ univ := by
  funext z s r
  simp [physicalMask]

theorem physicalMask_first [DecidableEq Y₁] (a : K) :
    physicalMask (ι := ι) t A B (fun s _ r σ ↦ firstLine c₁ D₁ a s r σ) =
      fun z s r ↦ univ.filter (fun e : L × L ↦ firstPass t B c₁ D₁ a z s r e.2) := rfl

theorem physicalMask_joint [DecidableEq Y₂]
    (D₂' : X → L → K → V K m → V K m → Y₁ → Finset Y₂) (a g : K) :
    physicalMask (ι := ι) t A B
      (fun s τ r σ i j ↦ secondLine c₁ c₂ D₂ a s r σ τ i j ∧
        secondLine c₁ c₂ D₂' g r s τ σ j i) =
      jointMask (secondPass t B c₁ c₂ D₂ a) (secondPass t A c₁ c₂ D₂' g) := by
  funext z s r
  ext e
  simp only [physicalMask, jointMask, mem_filter]
  rfl

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.physicalMask_full
#print axioms ExplicitRIP.SignList.physicalMask_first
#print axioms ExplicitRIP.SignList.physicalMask_joint

