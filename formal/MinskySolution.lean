import WordCost
import MinskyCompiler

/-! # A finite deterministic counter machine for full-support RIP -/

open ExplicitRIP.Bounded ExplicitRIP.Bounded.Schedule
open ExplicitRIP.Bounded.Construction ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Statement

/-- A fixed instruction table works for every n and for all entries of
the same matrix. There is no input describing an admissible support. -/
theorem machine_program :
    ∃ P : FiniteMachine, ∃ d : ℕ, Implementation P d M Slow.order shift table := by
  obtain ⟨p,hp,hw⟩ := Construction.Request.counter
  obtain ⟨code,_,hc⟩ := p.realize
  obtain ⟨d,hd⟩ := queries hp hw hc
  exact ⟨code.finite,d,implement hd⟩

/-- The goal uses only the standalone machine model and RIP specification. -/
theorem machine_answer : MachineGoal := by
  obtain ⟨P,d,hp⟩ := machine_program
  obtain ⟨C,hC,ha⟩ := Construction.guarantee
  exact ⟨by norm_num,P,d,M,Slow.order,shift,table,C,hC,hp,ha⟩

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.machine_program
#print axioms ExplicitRIP.Statement.machine_answer
