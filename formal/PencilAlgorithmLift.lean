import PencilAlgorithmTrace
import TracePencil

/-! # Evaluation of the symmetric polynomial over the node field -/

open Finset Module Polynomial ExplicitRIP.TracePencil
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Pencils

variable {F L E : Type} [Field F] [Field L] [Field E] [Algebra F E] [DecidableEq E] {m : ℕ}

lemma eval_coordinates (X : Listing F) {θ : E} (hθ : Generates F (2*m) θ)
    (x : E) (z : F) :
    eval z (representative (powerBasis X hθ) x) =
      ∑ k : Fin (2*m), expand X (2*m) θ x k * z^k.val := by
  simp only [representative, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rfl

variable [Fintype F] [Algebra L E] [DecidableEq L]

/-- Compute the evaluated matrix using field operations and one coordinate
expansion per entry. There is no enumeration of polynomial matrices. -/
def atNode (X : Listing F) (Y : Listing L) (a : L) (θ : E) (z : F) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j ↦ ∑ k : Fin (2*m),
    expand X (2*m) θ (entry F Y a θ i j) k * z^k.val

variable [Algebra F L] [Finite L]

theorem atNode_eq (X : Listing F) (Y : Listing L) {a : L} (ha : Generates F m a)
    {θ : E} (hθ : Generates F (2*m) θ) (z : F) :
    atNode (m:=m) X Y a θ z =
      (pencil (powerBasis X ha).basis (powerBasis X hθ)).map (eval z) := by
  ext i j
  let b : Basis (Fin m) F L := (powerBasis X ha).basis
  have hb : ∀ k : Fin m, b k = a^k.val := (powerBasis X ha).basis_eq_pow
  exact (congrArg (fun x ↦ ∑ k : Fin (2*m), expand X (2*m) θ x k * z^k.val)
    (entry_eq Y a b hb θ i j)).trans (eval_coordinates X hθ _ z).symm

variable [IsScalarTower F L E] [Finite E]

/-- Use the selected bases in the previous interpolation proof. -/
noncomputable def realize (X : Listing F) {a : L} (ha : Generates F m a)
    {θ : E} (hθ : Generates F (2*m) θ) : Realization F E m := by
  let b : Basis (Fin m) F L := (powerBasis X ha).basis
  let pb := powerBasis X hθ
  have hL : finrank F L = m := (powerBasis X ha).finrank
  have hE : finrank F E = 2*m := pb.finrank
  have hm : 0 < finrank F L := Module.finrank_pos
  have hθ' := gen_avoids (L := L) pb (by omega)
  refine ⟨pb.gen, ?_, ?_, moore E b, moore_isUnit b, pencil b pb, pencil_symm b pb,
    pencil_degree b pb hE, code b pb.gen, code_injective b pb.gen hθ', curve_special b pb⟩
  · rw [pb.natDegree_minpoly, ← pb.finrank, hE]
  · rintro ⟨z, hz⟩
    exact hθ' ⟨algebraMap F L z, (IsScalarTower.algebraMap_apply F L E z).symm.trans hz⟩

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.eval_coordinates
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.atNode_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.realize
