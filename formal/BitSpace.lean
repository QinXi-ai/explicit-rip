import BitProgram

/-! # Stack growth within a binary simulation

TM2 allows several nested pushes in a single transition. Counting the
maximum along a branch verifies that the simulator pushes at most once.
-/

open Turing Function
namespace ExplicitRIP.Tape

variable {F : Bounded.FiniteMachine}

private def pushes : Instr F → ℕ
  | .push _ _ q => pushes q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => max (pushes q) (pushes r)
  | .goto _ | .halt => 0

private theorem push_bound (q : Instr F) (v : Symbol) (s : Stacks F) (k : Key F) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length + pushes q := by
  induction q generalizing v s with
  | push r f q ih =>
    rw [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = r
    · subst k
      rw [update_self, List.length_cons]
      omega
    · rw [update_of_ne h]
      omega
  | pop r f q ih =>
    rw [TM2.stepAux, pushes]
    refine (ih _ _).trans ?_
    by_cases h : k = r
    · subst k
      rw [update_self, List.length_tail]
      omega
    · rw [update_of_ne h]
  | peek _ _ _ ih | load _ _ ih => exact ih _ _
  | branch f q r ih jh =>
    rw [TM2.stepAux, pushes]
    cases f v
    · exact (jh _ _).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih _ _).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto | halt => exact le_rfl

private theorem program_pushes (q : Label F) : pushes (program F q) ≤ 1 := by
  cases q with
  | run a => rw [program]; cases F.code a <;> exact Nat.zero_le _
  | _ => exact le_rfl

theorem growth_one {s u : Config F} (h : TM2.step (program F) s = some u) (k : Key F) :
    (u.stk k).length ≤ (s.stk k).length + 1 := by
  obtain ⟨_ | q,v,S⟩ := s
  · cases h
  obtain rfl := Option.some.inj h
  exact (push_bound (program F q) v S k).trans (Nat.add_le_add_left (program_pushes q) _)

theorem growth {s u : Config F} {t : ℕ}
    (h : (binary F).tick^[t] (some s) = some u) (k : Key F) :
    (u.stk k).length ≤ (s.stk k).length + t := by
  induction t generalizing u with
  | zero =>
    obtain rfl := Option.some.inj h
    exact le_rfl
  | succ t ih =>
    rw [iterate_succ_apply'] at h
    cases ht : (binary F).tick^[t] (some s) with
    | none => rw [ht] at h; cases h
    | some v =>
      rw [ht] at h
      exact (growth_one (s := v) h k).trans (Nat.succ_le_succ (ih ht))

end ExplicitRIP.Tape

#print axioms ExplicitRIP.Tape.growth
