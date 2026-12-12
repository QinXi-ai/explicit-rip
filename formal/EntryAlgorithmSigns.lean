import ResizeAlgorithmBase
import CrossGeometryBase

/-! # Signs for normalized tensor products -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


/-- A Boolean sign is true precisely when the entry is positive. -/
def timesSign (b c : Bool) : Bool := decide (b = c)

theorem timesSign_entry (m n : ℕ) (b c : Bool) :
    entry m b * entry n c = entry (m*n) (timesSign b c) := by
  cases b <;> cases c <;>
    simp [entry,timesSign,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm]

theorem entry_card {A B : Type} [Fintype A] [Fintype B] (b c : Bool) :
    entry (Fintype.card A) b * entry (Fintype.card B) c =
      entry (Fintype.card (A × B)) (timesSign b c) := by
  rw [timesSign_entry, Fintype.card_prod]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.timesSign_entry
#print axioms ExplicitRIP.RipSize.Algorithm.entry_card
