import PencilAlgorithmSizes
import RipAlgorithmBatch

/-! # Two executable symmetric matrix pencils at the prescribed dimensions

The selectors use the fixed binary representation at each level of the
tower. Their search spaces are individual elements, pairs or triples for
the field laws, and coordinate vectors representing a single field element.
-/

open ExplicitRIP.Slope ExplicitRIP.Geometry ExplicitRIP.LineLists
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm

def firstPencil (j E : ℕ) : FirstColor j E → Mtx (Scalar j) (m j E) :=
  Pencils.choosePencil (80*j) (n₀ j E / samplerM₁ 4459) (d E)
    (b j * samplerM₁ 4459) (m j E)

def secondPencil (j E : ℕ) : SecondColor j E → Mtx (Scalar j) (m j E) :=
  Pencils.choosePencil (80*j) (n₀ j E / samplerM₂ 4459) (d E)
    (b j * samplerM₂ 4459) (m j E)

variable {j E : ℕ} [NeZero j] (a : Admissible j E)

include a in
theorem firstPencil_meets : Pencils.Meets (T E) (firstPencil j E) :=
  Pencils.admissible_meets a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000)

include a in
theorem secondPencil_meets : Pencils.Meets (T E) (secondPencil j E) :=
  Pencils.admissible_meets a (samplerM₂_pos 4459) dvd_rfl

def firstPencilData : PencilData (Scalar j) (FirstColor j E) j E :=
  ⟨firstPencil j E,(firstPencil_meets a).1,(firstPencil_meets a).2⟩

def secondPencilData : PencilData (Scalar j) (SecondColor j E) j E :=
  ⟨secondPencil j E,(secondPencil_meets a).1,(secondPencil_meets a).2⟩

@[simp] theorem firstPencilData_M : (firstPencilData a).M = firstPencil j E := rfl
@[simp] theorem secondPencilData_M : (secondPencilData a).M = secondPencil j E := rfl

/-- Replace both fields of an existing color witness. The sampler
inequalities concern only Z₁ and Z₂ and remain unchanged. -/
def withPencils {c : ℝ} (colors : Colors (Scalar j) c j E) : Colors (Scalar j) c j E :=
  { colors with P₁ := firstPencilData a, P₂ := secondPencilData a }

theorem withPencils_matrix {c : ℝ} (colors : Colors (Scalar j) c j E)
    (z : FirstColor j E × SecondColor j E) :
    (withPencils a colors).matrix z = firstPencil j E z.1 + secondPencil j E z.2 := rfl

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.firstPencil
#print axioms ExplicitRIP.RipSize.Algorithm.secondPencil
#print axioms ExplicitRIP.RipSize.Algorithm.firstPencil_meets
#print axioms ExplicitRIP.RipSize.Algorithm.secondPencil_meets
#print axioms ExplicitRIP.RipSize.Algorithm.firstPencilData
#print axioms ExplicitRIP.RipSize.Algorithm.secondPencilData
#print axioms ExplicitRIP.RipSize.Algorithm.withPencils_matrix
