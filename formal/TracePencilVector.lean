import TracePencilLift

/-! # Vector polynomials attached to the symmetric matrix pencil

We use ordered pairs (y,p). At a base-field point z the vector polynomial
encodes exactly p + B(z)y, with the fixed matrix R acting on the output.
-/

open Polynomial
open scoped Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

abbrev Point (F : Type) (m : ℕ) := (Fin m → F) × (Fin m → F)

variable {F E : Type} [Field F] [Field E] [Algebra F E] {m : ℕ}

/-- The projection in normalized F-coordinates. -/
def project (B : Matrix (Fin m) (Fin m) F[X]) (z : F) (x : Point F m) : Fin m → F :=
  x.2 + B.map (eval z) *ᵥ x.1

/-- Embed a vector over F into E and change output coordinates by R. -/
def encode (R : Matrix (Fin m) (Fin m) E) (v : Fin m → F) : Fin m → E :=
  R *ᵥ (algebraMap F E ∘ v)

theorem encode_injective (R : Matrix (Fin m) (Fin m) E) (hR : IsUnit R) :
    Function.Injective (encode (F := F) R) := by
  intro v w hvw
  have h : algebraMap F E ∘ v = algebraMap F E ∘ w := Matrix.mulVec_injective_of_isUnit hR hvw
  exact funext fun i ↦ (algebraMap F E).injective (congrFun h i)

/-- The vector polynomial R p + R B(X) y over E. -/
def curve (R : Matrix (Fin m) (Fin m) E) (B : Matrix (Fin m) (Fin m) F[X])
    (x : Point F m) (i : Fin m) : E[X] :=
  C (encode R x.2 i) +
    ∑ j, C (R i j) * ∑ l, (B j l).map (algebraMap F E) * C (algebraMap F E (x.1 l))

theorem curve_degree (R : Matrix (Fin m) (Fin m) E) (B : Matrix (Fin m) (Fin m) F[X])
    (hB : ∀ j l, (B j l).natDegree < 2*m) (x : Point F m) (i : Fin m) :
    (curve R B x i).natDegree < 2*m := by
  have hp : 0 < 2*m := Nat.mul_pos (by decide) (Nat.zero_le i.val |>.trans_lt i.isLt)
  unfold curve
  apply (natDegree_add_le _ _).trans_lt
  refine max_lt (by simpa only [natDegree_C] using hp) (sum_degree_lt hp _ fun j ↦ ?_)
  apply (natDegree_C_mul_le _ _).trans_lt
  refine sum_degree_lt hp _ fun l ↦ ?_
  exact (natDegree_mul_C_le _ _).trans_lt (natDegree_map_le.trans_lt (hB j l))

/-- Evaluation at an arbitrary element of the large field. -/
theorem curve_eval (R : Matrix (Fin m) (Fin m) E) (B : Matrix (Fin m) (Fin m) F[X])
    (x : Point F m) (z : E) (i : Fin m) :
    (curve R B x i).eval z =
      encode R x.2 i + (R *ᵥ B.map (aeval z) *ᵥ (algebraMap F E ∘ x.1)) i := by
  simp only [curve, eval_add, eval_C, eval_finsetSum, eval_mul, eval_map_algebraMap,
    Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply]

/-- At every list location z the polynomial encodes the projected input. -/
theorem curve_base (R : Matrix (Fin m) (Fin m) E) (B : Matrix (Fin m) (Fin m) F[X])
    (x : Point F m) (z : F) (i : Fin m) :
    (curve R B x i).eval (algebraMap F E z) = encode R (project B z x) i := by
  have hB : B.map (aeval (algebraMap F E z)) = (B.map (eval z)).map (algebraMap F E) := by
    ext u v
    simp only [Matrix.map_apply, aeval_algebraMap_apply E z, coe_aeval_eq_eval]
  have hv : algebraMap F E ∘ project B z x =
      algebraMap F E ∘ x.2 + (B.map (eval z)).map (algebraMap F E) *ᵥ
        (algebraMap F E ∘ x.1) := by
    funext j
    simp only [Function.comp_apply, project, Pi.add_apply, map_add, RingHom.map_mulVec]
  rw [curve_eval, hB, encode, encode, hv, Matrix.mulVec_add]
  rfl

end
end ExplicitRIP.TracePencil
