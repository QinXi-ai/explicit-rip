import CounterArithmetic
import CounterExtrasMath

/-!
# Both base-two logarithms and the minimum factor on counters

For input n the ceiling logarithm and divisor scans each use n outer
iterations. Capped doubling keeps the powers of two within n. The
divisibility test includes both exceptional inputs.
-/

namespace ExplicitRIP.Bounded.PC

open CounterExtras

variable {I : Type} {X : I → Store} {S f : I → ℕ}

theorem clog (hf : PC X S f) : PC X S (fun i ↦ Nat.clog 2 (f i)) := by
  let v := fun i t ↦ Min.min t (Nat.clog 2 (f i))
  have hz : PC X S (fun i ↦ v i 0) :=
    (PC.const X S 0).congr fun _ ↦ (Nat.zero_min _).symm
  have hv : PC X S (fun i ↦ v i (f i)) := by
    refine PC.loop v hf hz hf.bound ?_ ?_
    · exact fun _ _ ht ↦ (min_le_left _ _).trans ht
    · intro J Y r lift t ht _ hu
      have h := lift hf
      have hp := (PC.const Y (S ∘ r) 2).powMin ht h
      exact ((hp.lt h).ite hu.succ hu).congr fun _ ↦ clog_step _ _
  exact hv.congr fun _ ↦ min_eq_right (clog_bound _)

theorem log (hf : PC X S f) : PC X S (fun i ↦ Nat.log 2 (f i)) :=
  hf.succ.clog.pred.congr fun _ ↦ log_eq _

theorem minFac (hf : PC X S f) : PC X S (fun i ↦ Nat.minFac (f i)) := by
  let v := fun i t ↦ Min.min (t+2) (Nat.minFac (f i))
  have hz : PC X S (fun i ↦ v i 0) :=
    ((hf.eq (PC.const X S 1)).ite (PC.const X S 1) (PC.const X S 2)).congr
      fun _ ↦ factor_start _
  have hv : PC X S (fun i ↦ v i (f i)) := by
    refine PC.loop v hf hz (hf.bound.add (Within.const S 2)) ?_ ?_
    · exact fun _ _ ht ↦ (min_le_left _ _).trans (Nat.add_le_add_right ht 2)
    · intro J Y r lift t _ _ hu
      exact (((lift hf).mod hu).isZero.ite hu hu.succ).congr fun _ ↦ factor_step _ _
  exact hv.congr fun _ ↦ min_eq_right (factor_bound _)

end ExplicitRIP.Bounded.PC

#print axioms ExplicitRIP.Bounded.PC.clog
#print axioms ExplicitRIP.Bounded.PC.log
#print axioms ExplicitRIP.Bounded.PC.minFac
