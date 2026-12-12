import TracePencilSpecial

/-! # A symmetric polynomial pencil over a finite field tower

The construction uses the dimensions of L and E over F. The resulting
data retain only the base field, the evaluation field and the vector
length. A change of input coordinates may be any injective map into pairs
of F-vectors, including a nonlinear shift of p by a function of y.
-/

open Module Polynomial

namespace ExplicitRIP.TracePencil
noncomputable section

/-- Data for interpolation, including the common matrix B for every
list location and the common injective input parameter α. -/
structure Realization (F E : Type) [Field F] [Fintype F] [Field E] [Algebra F E] (m : ℕ) where
  θ : E
  θ_degree : (minpoly F θ).natDegree = 2*m
  hθ : θ ∉ Set.range (algebraMap F E)
  R : Matrix (Fin m) (Fin m) E
  hR : IsUnit R
  B : Matrix (Fin m) (Fin m) F[X]
  hB : B.IsSymm
  degree : ∀ i j, (B i j).natDegree < 2*m
  α : Point F m → E
  hα : Function.Injective α
  special : ∀ x i, (curve R B x i).eval θ = α x ^ (Fintype.card F ^ i.val)

/-- Construct the data from the degrees of a finite field tower.
Both the basis of L and a generator of E over F are supplied internally. -/
def ofTower (F L E : Type) [Field F] [Fintype F] [Field L] [Finite L] [Field E] [Finite E]
    [Algebra F L] [Algebra F E] [Algebra L E] [IsScalarTower F L E] {m : ℕ}
    (hL : finrank F L = m) (hE : finrank F E = 2*m) : Realization F E m := by
  let b := Module.finBasisOfFinrankEq F L hL
  let pb := Field.powerBasisOfFiniteOfSeparable F E
  have hm : 0 < finrank F L := Module.finrank_pos
  have hθ := gen_avoids (L := L) pb (by omega)
  refine ⟨pb.gen, ?_, ?_, moore E b, moore_isUnit b, pencil b pb, pencil_symm b pb,
    pencil_degree b pb hE, code b pb.gen, code_injective b pb.gen hθ, curve_special b pb⟩
  · rw [pb.natDegree_minpoly, ← pb.finrank, hE]
  · rintro ⟨z, hz⟩
    exact hθ ⟨algebraMap F L z, (IsScalarTower.algebraMap_apply F L E z).symm.trans hz⟩

variable {F E : Type} [Field F] {m : ℕ}

/-- Normalized input after the fixed shift of p and inverse dilation of y. -/
def normalize (f : (Fin m → F) → (Fin m → F)) (t : F) (x : Point F m) : Point F m :=
  (t⁻¹ • x.1, x.2 + f x.1)

theorem normalize_injective (f : (Fin m → F) → (Fin m → F)) (t : F) (ht : t ≠ 0) :
    Function.Injective (normalize f t) := by
  intro x y h
  obtain ⟨hy, hp⟩ := Prod.mk.inj h
  have he : x.1 = y.1 := funext fun i ↦ mul_left_cancel₀ (inv_ne_zero ht) (congrFun hy i)
  rw [he] at hp
  exact Prod.ext he (add_right_cancel hp)

namespace Realization
variable [Fintype F] [Field E] [Algebra F E] (A : Realization F E m)

/-- The matrices at the nodes are symmetric over F. -/
theorem base_symm (z : F) : (A.B.map (eval z)).IsSymm := A.hB.map _

theorem encode_inj : Function.Injective (encode (F := F) A.R) := encode_injective _ A.hR

/-- Truncate to the first j coordinates after any injective parametrization. -/
def polynomials {T : Type} (g : T → Point F m) {j : ℕ} (hj : j ≤ m)
    (x : T) (i : Fin j) : E[X] := curve A.R A.B (g x) (Fin.castLE hj i)

variable {T : Type} (g : T → Point F m) {j : ℕ} (hj : j ≤ m)

theorem parameter_injective (hg : Function.Injective g) :
    Function.Injective (A.α ∘ g) := A.hα.comp hg

theorem polynomials_degree (x : T) (i : Fin j) :
    (A.polynomials g hj x i).natDegree < 2*m := curve_degree A.R A.B A.degree _ _

theorem polynomials_special (x : T) (i : Fin j) :
    (A.polynomials g hj x i).eval A.θ = (A.α ∘ g) x ^ (Fintype.card F ^ i.val) :=
  A.special (g x) (Fin.castLE hj i)

theorem polynomials_base (x : T) (z : F) (i : Fin j) :
    (A.polynomials g hj x i).eval (algebraMap F E z) =
      encode A.R (project A.B z (g x)) (Fin.castLE hj i) :=
  curve_base A.R A.B _ _ _

end Realization
end
end ExplicitRIP.TracePencil

#print axioms ExplicitRIP.TracePencil.ofTower
#print axioms ExplicitRIP.TracePencil.normalize_injective
#print axioms ExplicitRIP.TracePencil.Realization.polynomials_degree
#print axioms ExplicitRIP.TracePencil.Realization.polynomials_special
#print axioms ExplicitRIP.TracePencil.Realization.polynomials_base
