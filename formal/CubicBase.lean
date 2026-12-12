import DualMoments
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The polynomial used in the affine source construction -/

namespace ExplicitRIP.Cubic
noncomputable section

variable {E : Type} [Field E]

/-- The triple product has binary degree three. The other terms control
the restrictions to two-dimensional affine planes over the large field. -/
def cubic (x : Fin 3 → E) : E := x 0*x 1*x 2 + x 0^17 + x 1^9 + x 2^5

end
end ExplicitRIP.Cubic
