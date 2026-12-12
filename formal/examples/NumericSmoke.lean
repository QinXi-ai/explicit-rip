import NumericDigits

/-! # Integer checks on the requested numerator bits

The strict inequality after clearing denominators is
|u * 2^w - 2^p| < 2^w, where u is reconstructed from the returned bits.
-/

open ExplicitRIP.Statement
namespace ExplicitRIP.Examples.NumericSmoke

def numerator (w p : ℕ) : ℕ :=
  ((List.finRange (p+1)).map fun k ↦ if magnitude w p k then 2^k.val else 0).sum

#guard (List.range 9).map (numerator 3) == [0, 0, 0, 1, 2, 4, 8, 16, 32]
#guard (List.range 9).map (numerator 0) == [1, 2, 4, 8, 16, 32, 64, 128, 256]
#guard (List.range 32).all fun w ↦ (List.range 32).all fun p ↦
  let v := numerator w p * 2^w
  decide (v ≤ 2^p ∧ 2^p < v + 2^w)

end ExplicitRIP.Examples.NumericSmoke
