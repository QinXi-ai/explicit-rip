import FrameLinesBase
import SignListFrameData

/-! # The ordered group pairing for the actual auxiliary frame -/

open Finset Real ExplicitRIP.Frame
open ExplicitRIP.Geometry (V Mtx)
open scoped ComplexConjugate Classical

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H S T U N L R ι : Type} {m : ℕ}
variable [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable [Field K] [Fintype K] [Algebra (ZMod 2) K] [Fintype ι]
variable {ℓ : ℝ} (D : FrameData K B I H S T U N L R ℓ)
variable (A : K → S → L → V K m → Mtx K m)

local notation "W" => Signal K m S L ι R (EuclideanSpace ℂ T)

def maskedForm (a g : K) (M : Coord K m ι → S → S → Finset (L × L)) (u v : W) : ℂ :=
  pairForm (inner ℂ (scalarColumn D.b (D.e a)) (scalarColumn D.b (D.e g)))
    (D.C (D.e a)) (D.C (D.e g)) M (leftTransform (a+g) (A a) u)
    (fun _ ↦ rightTransform (a+g) (A g) v)

def fullForm (a g : K) (u v : W) : ℂ :=
  D.maskedForm A a g (fun _ _ _ ↦ univ) u v

def firstForm (a g : K) (F : Coord K m ι → S → S → L → Prop) (u v : W) : ℂ :=
  pairForm (inner ℂ (scalarColumn D.b (D.e a)) (scalarColumn D.b (D.e g)))
    (D.C (D.e a)) (D.C (D.e g)) (fun _ _ _ ↦ univ)
    (leftTransform (a+g) (A a) u) (mixedInput F (a+g) (A g) v)

/-- E, J, Z and O are the special, recorded, unrecorded and ordinary
candidate inputs. Every family is indexed by source group, then target. -/
def mainTerms (E J Z O : K → K → W)
    (F : K → K → Coord K m ι → S → S → L → Prop)
    (G : K → K → Coord K m ι → S → S → L → L → Prop) (a g : K) : ℂ :=
  D.fullForm A a g (E a g) (E g a) +
  D.fullForm A a g (E a g) (J g a) +
  conj (D.fullForm A g a (E g a) (J a g)) +
  D.firstForm A a g (F g a) (E a g) (Z g a) +
  conj (D.firstForm A g a (F a g) (E g a) (Z a g)) +
  D.maskedForm A a g (jointMask (G g a) (G a g)) (O a g) (O g a)

end
end ExplicitRIP.SignList.FrameData
