import EntryAlgorithmModulation
import SignListModulated

/-! # The Frobenius trace sign and the middle matrix factor -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open ExplicitRIP.SignList

namespace Binary

variable {n r : ℕ} [NeZero n]

/-- Absolute trace tested inside the extension field. -/
def traceZero (x : Scalar n) : Bool :=
  decide ((∑ i ∈ range n, x^(2^i)) = 0)

theorem traceZero_iff (x : Scalar n) :
    traceZero x = true ↔ Algebra.trace (ZMod 2) (Scalar n) x = 0 := by
  have ht := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (Scalar n) x
  rw [dimension, Nat.card_eq_fintype_card, ZMod.card] at ht
  rw [traceZero, decide_eq_true_eq, ← ht, map_eq_zero]

/-- The arithmetic expression is kept over the scalar field until the
single final trace test. -/
def middleBit (a : Scalar n) (B : V (Scalar n) r → Mtx (Scalar n) r)
    (v x : Point (Scalar n) r) : Bool :=
  traceZero (a^2 * (v.1 ⬝ᵥ v.2.1) + (v.1 ⬝ᵥ (B x.2.1 *ᵥ v.2.2)) + a * (v.2.1 ⬝ᵥ v.2.2)
    + (x.1 ⬝ᵥ v.1) + (x.2.1 ⬝ᵥ v.2.1) + (x.2.2 ⬝ᵥ v.2.2))

theorem middle_entry (a : Scalar n) (B : V (Scalar n) r → Mtx (Scalar n) r)
    (v x : Point (Scalar n) r) :
    middle a B v x = entry (Fintype.card (Point (Scalar n) r)) (middleBit a B v x) := by
  change middle a B v x = entry _ (traceZero (phase a B v x))
  simp only [middle, middle_amplitude, entry, traceZero_iff, χ]
  split <;> simp

variable {l : ℕ} [NeZero l] (h : n*r + n*r = 6400*l)

def atomBit (a : Scalar n) (B : V (Scalar n) r → Mtx (Scalar n) r)
    (p x : Atom (Scalar n) r (Scalar l)) : Bool :=
  timesSign (middleBit a B p.1 x.1) (modulationBit h x.1.2 x.2 p.2)

theorem atom_entry {Y S L : Type} (M : Y → Mtx (Scalar n) r)
    (c : Scalar n → S → L → V (Scalar n) r → Y) (a : Scalar n) (s : S) (τ : L)
    (p x : Atom (Scalar n) r (Scalar l)) :
    modulated M c (modColumns h) a s τ p x =
      entry (Fintype.card (Atom (Scalar n) r (Scalar l))) (atomBit h a (M ∘ c a s τ) p x) := by
  rw [modulated, middle_entry, modulation_entry, entry_card]
  rfl

end Binary

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.traceZero_iff
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.middle_entry
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.atom_entry
