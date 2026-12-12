import WordRowsGuarantee
import WordRowsQuery
import MinskyRowsStatement
import MinskyCompiler
import MinskyTableBounds

/-! # One finite counter machine for every prescribed row count

The machine returns the column count and sparsity order in two header
queries, then one bit per entry. The row count fixes the common inverse
square root in the exact matrix. Neither the program nor any query
uses a sparse support as input.
-/

open ExplicitRIP.Bounded ExplicitRIP.Bounded.Schedule
open ExplicitRIP.Bounded.Construction ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Statement

/-- All matrix queries, including the two headers, cost at most three
additional powers of the size parameter over the individual bound. -/
theorem row_total_count (m d : ℕ) : (m * N m + 2) * (m + 2)^d ≤ (m + 2)^(d + 3) := by
  have hs := (columns_le m).trans (Nat.pow_le_pow_left (show m + 1 ≤ m + 2 by omega) 2)
  have ht : 2 ≤ 2 * (m + 2)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h := Nat.add_le_add (Nat.mul_le_mul_left m hs) ht
  rw [← Nat.add_mul, ← pow_succ'] at h
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ h

theorem machine_rows_program :
    ∃ P : FiniteMachine, ∃ d : ℕ,
      ImplementationRows P d (Slow.columns multiplier) Slow.order rowTable := by
  obtain ⟨p, hp, hw⟩ := RowRequest.counter
  obtain ⟨P, k, hc⟩ := p.realize_finite
  have h₁ := ((Within.val RowRequest.m).add RowRequest.first).add RowRequest.second
  obtain ⟨d, hd⟩ := ((h₁.add hw).add (Within.const RowRequest.m 2)).pow k
  have h (m r c : ℕ) (hr : r ≤ m) (hcol : c ≤ (m + 1)^2) :
      RunBound P d m r c (rowReply m r c) := by
    let u : RowRequest := ⟨m, r, c, hr, hcol⟩
    obtain ⟨t, ht, he⟩ := hc m r c
    have eq : (p.run (input m r c)).1 = rowReply m r c := hp u
    rw [eq] at he
    exact ⟨t, ht.trans (hd u), he, fun _ hu ↦ FiniteMachine.intermediate_sum he hu⟩
  refine ⟨P, d, columns_le, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (row_total_count m d).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · intro m
    change RunBound P d m 0 0 (N m)
    rw [← rowReply_columns]
    exact h _ _ _ (Nat.zero_le _) (Nat.zero_le _)
  · intro m
    rw [← rowReply_order]
    exact h _ _ _ (Nat.zero_le _) (Nat.succ_le_iff.mpr (by positivity))
  · intro m i j
    rw [← rowReply_entry]
    exact h _ _ _ i.isLt (j.isLt.trans_le (columns_le m)).le

/-- All supports, with a single finite program fixed before any row count. -/
theorem machine_rows_answer : RowsGoal := by
  obtain ⟨P, d, hp⟩ := machine_rows_program
  obtain ⟨C, hC, ha⟩ := rowGuarantee
  exact ⟨by norm_num, P, d, Slow.columns multiplier, Slow.order, rowTable, C, hC, hp, ha⟩

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.row_total_count
#print axioms ExplicitRIP.Statement.machine_rows_program
#print axioms ExplicitRIP.Statement.machine_rows_answer
