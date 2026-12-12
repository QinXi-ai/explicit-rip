import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

/-!
# Small accumulator invariants for logarithms and least divisors

Doubling always stops at the original input. Trial division stops at
the first divisor, with the conventions of Nat.minFac at zero and one.
-/

namespace ExplicitRIP.Bounded.CounterExtras

theorem clog_step (n t : ℕ) :
    (if min n (2^t) < n then min t (Nat.clog 2 n) + 1 else min t (Nat.clog 2 n)) =
      min (t+1) (Nat.clog 2 n) := by
  have h : t < Nat.clog 2 n ↔ 2^t < n := Nat.lt_clog_iff_pow_lt (by decide)
  split <;> omega

theorem clog_bound (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

theorem log_eq (n : ℕ) : Nat.clog 2 (n+1) - 1 = Nat.log 2 n := by
  by_cases hn : n = 0
  · simp [hn]
  have h₁ : Nat.clog 2 (n+1) ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n)
  have h₂ : Nat.log 2 n < Nat.clog 2 (n+1) :=
    Nat.log_lt_of_lt_pow hn (Nat.le_pow_clog (by decide) (n+1))
  omega

theorem factor_start (n : ℕ) : (if n = 1 then 1 else 2) = min 2 n.minFac := by
  split
  · rename_i hn
    simp [hn]
  · rename_i hn
    exact (min_eq_left (Nat.minFac_prime hn).two_le).symm

theorem factor_step (n t : ℕ) :
    let u := min (t+2) n.minFac
    (if n % u = 0 then u else u+1) = min (t+1+2) n.minFac := by
  dsimp only
  rcases le_or_gt n.minFac (t+2) with h|h
  · rw [min_eq_right h,ite_eq_left (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _))]
    omega
  · have hn : n % (t+2) ≠ 0 :=
      fun hm ↦ h.not_ge (Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm))
    rw [min_eq_left h.le,ite_eq_right hn]
    omega

theorem factor_bound (n : ℕ) : n.minFac ≤ n+2 := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  exact (Nat.minFac_le h).trans (Nat.le_add_right _ _)

end ExplicitRIP.Bounded.CounterExtras

#print axioms ExplicitRIP.Bounded.CounterExtras.log_eq
#print axioms ExplicitRIP.Bounded.CounterExtras.clog_step
#print axioms ExplicitRIP.Bounded.CounterExtras.factor_step
