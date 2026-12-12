import EntryAlgorithmFrequency
import RipBudgetsContacts

/-! # Executable mixed-radix indexing of the three tensor factors -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


abbrev ModLabel (E : ℕ) := Binary.Scalar (100*E)
abbrev BaseRow (j E : ℕ) := RowIndex (Scalar j) (ModLabel E) j E
abbrev BaseCol (j E : ℕ) := ColIndex (Scalar j) (ModLabel E) j E

theorem label_card (E : ℕ) : Fintype.card (ModLabel E) = T E := Binary.card _

def pairIndex {A B : Type} {u v : ℕ} (a : A ≃ Fin u) (b : B ≃ Fin v) :
    A × B ≃ Fin (u*v) := (Equiv.prodCongr a b).trans finProdFinEquiv

def frameRowIndex (j : ℕ) :
    ScalarRow j × SeedRow j × MaskRow j ≃ Fin (T₀ j) :=
  (pairIndex (Equiv.refl _) (pairIndex finFunctionFinEquiv (Equiv.refl _))).trans
    (finCongr (show h j * (K j ^ batch j * NF j) = T₀ j from (mul_assoc _ _ _).symm))

def frameColIndex (j : ℕ) : FrameIndex j ≃ Fin (R j) :=
  pairIndex (Equiv.refl _) (Equiv.refl _)

variable {j E : ℕ} (a : Admissible j E)

def tupleIndex : V (Scalar j) (m j E) ≃ Fin (q E) :=
  (vectorIndex j (m j E)).trans (finCongr a.field_card)

def atomIndex : Atom (Scalar j) (m j E) (ModLabel E) ≃ Fin (q E ^ 3 * T E) :=
  let e := tupleIndex a
  (pairIndex (pairIndex e (pairIndex e e)) (Binary.code (100*E))).trans
    (finCongr (by change q E * (q E * q E) * T E = _; ring))

def rowIndex : BaseRow j E ≃ Fin (2^rowBits j E) :=
  (pairIndex (frameRowIndex j) (atomIndex a)).trans
    (finCongr ((mul_assoc _ _ _).symm.trans (RipSize.rows j E)))

def colIndex : BaseCol j E ≃ Fin (2^colBits j E) :=
  let f : Scalar j ≃ Fin (Q j) := (Binary.code _).trans (finCongr (Q_bits j).symm)
  (pairIndex f (pairIndex (Equiv.refl (FirstSeed j)) (pairIndex (Equiv.refl (SecondSeed j))
    (pairIndex (atomIndex a) (frameColIndex j))))).trans (finCongr (by
      rw [← cols,G]
      ring))

include a

theorem row_count : Fintype.card (BaseRow j E) = 2^rowBits j E :=
  (Fintype.card_congr (rowIndex a)).trans (Fintype.card_fin _)

theorem col_count : Fintype.card (BaseCol j E) = 2^colBits j E :=
  (Fintype.card_congr (colIndex a)).trans (Fintype.card_fin _)

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.rowIndex
#print axioms ExplicitRIP.RipSize.Algorithm.colIndex
#print axioms ExplicitRIP.RipSize.Algorithm.row_count
#print axioms ExplicitRIP.RipSize.Algorithm.col_count
