import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Sqrt

/-! # Loop invariants for decoding pairs and exclusive or -/

namespace ExplicitRIP.Bounded.CounterPair

lemma sqrt_step (a t : ℕ) :
    (if (t+1)*(t+1) ≤ a then t+1 else min (Nat.sqrt a) t) = min (Nat.sqrt a) (t+1) := by
  simp only [← Nat.le_sqrt]
  split <;> omega

lemma xor_le_sum (a b : ℕ) : a ^^^ b ≤ a+b := by
  refine le_trans (b := a ||| b) ?_ Nat.or_le_add
  apply Nat.le_of_testBit
  intro i
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-- Only the place value is capped. Past the last possible nonzero bit both
quotients vanish, so the state is identical to the uncapped binary prefix. -/
lemma xor_step (a b t : ℕ) :
    let d := min (a+b+1) (2^t)
    (a ^^^ b) % 2^t + d * ((a/d + b/d) % 2) = (a ^^^ b) % 2^(t+1) := by
  dsimp only
  rw [Nat.mod_pow_succ, Nat.xor_div_two_pow, Nat.xor_mod_two_eq]
  rcases le_total (2^t) (a+b+1) with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h, Nat.div_eq_of_lt (show a < a+b+1 by omega),
      Nat.div_eq_of_lt (show b < a+b+1 by omega), Nat.div_eq_of_lt (show a < 2^t by omega),
      Nat.div_eq_of_lt (show b < 2^t by omega)]
    simp

lemma xor_end (a b : ℕ) : (a ^^^ b) % 2^(a+b) = a ^^^ b :=
  Nat.mod_eq_of_lt ((xor_le_sum a b).trans_lt Nat.lt_two_pow_self)

end ExplicitRIP.Bounded.CounterPair

#print axioms ExplicitRIP.Bounded.CounterPair.sqrt_step
#print axioms ExplicitRIP.Bounded.CounterPair.xor_le_sum
#print axioms ExplicitRIP.Bounded.CounterPair.xor_step
#print axioms ExplicitRIP.Bounded.CounterPair.xor_end
