import PencilCostPower
import PencilAlgorithmLift

/-! # Materializing the trace dual and the polynomial matrix before node evaluation -/

open ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

def indices (n : ℕ) : Listing (Fin n) := ⟨n, Equiv.refl _⟩

namespace Arithmetic

variable {F L E : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] [Field E] [Fintype E] [DecidableEq E]
  [Algebra F L] [Algebra F E] [Algebra L E]
  {X : Listing F} {Y : Listing L} {Z : Listing E}
  (S : Arithmetic X) (U : Arithmetic Y) (V : Arithmetic Z) {m : ℕ}

/-- One dual value per index, already mapped into the top field. -/
def dualTable (F : Type) [Fintype F] (Z : Listing E) (m : ℕ) (a : L) :
    Table (indices m) Z :=
  table (indices m) Z fun i ↦ algebraMap L E (U.dualValue F a i)

/-- Build each coefficient vector once, before the node z is supplied. -/
def polynomialTable (X : Listing F) (m : ℕ) (a : L) (θ : E) :
    Table (pairs (indices m) (indices m)) (X.words (2*m)) :=
  let duals := U.dualTable F Z m a
  table (pairs (indices m) (indices m)) (X.words (2*m)) fun ij ↦
    let x := duals.read ij.1
    let y := V.times.read (θ,duals.read ij.2)
    let w := V.total fun k : Fin m ↦
      V.times.read (V.power x (Fintype.card F ^ k.val), V.power y (Fintype.card F ^ k.val))
    V.coefficients X (2*m) θ w

omit [Fintype L] [Fintype E] [DecidableEq F] [Algebra F L] in
theorem polynomialTable_eq (a : L) (θ : E) (i j : Fin m) :
    (polynomialTable U V X m a θ).read (i,j) =
      expand X (2*m) θ (entry F Y a θ i j) := by
  simp only [polynomialTable,dualTable,read_table,dualValue_eq,times_eq,total_eq,power_eq,
    coefficients_eq,entry]

def values (P : Table (pairs (indices m) (indices m)) (X.words (2*m))) :
    F → Matrix (Fin m) (Fin m) F :=
  fun z ↦ Matrix.of fun i j ↦
    let v := P.read (i,j)
    S.total fun k : Fin (2*m) ↦ S.times.read (v k,S.power z k.val)

def nodes (m : ℕ) : F → Matrix (Fin m) (Fin m) F :=
  let a := U.origin X m
  let θ := V.origin X (2*m)
  let P := polynomialTable U V X m a θ
  S.values P

theorem nodes_eq (m : ℕ) (z : F) :
    nodes S U V m z = atNode (m:=m) X Y (generator F m Y) (generator F (2*m) Z) z := by
  ext i j
  simp only [nodes,values,origin_eq,Matrix.of_apply,total_eq,times_eq,power_eq,polynomialTable_eq,
    atNode]

omit [Fintype L] [Fintype E] [DecidableEq F] [Algebra F L] in
theorem polynomialTable_size (a : L) (θ : E) (m : ℕ) :
    (polynomialTable U V X m a θ).codes.toArray.size = m^2 := by
  rw [Vector.size_toArray,sq]
  rfl

end Arithmetic
end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.polynomialTable_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.nodes_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.polynomialTable_size
