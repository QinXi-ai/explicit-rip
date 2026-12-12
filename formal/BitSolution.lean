import BitConsequence
import BitSimulation
import MinskySolution
import WordRowsSolution

/-! # A fixed binary Turing machine for each dimension prescription

Both propositions are specified in BitStatement. The input consists of
the prescribed dimension and two query indices. No advice or description
of a support is available to the machine.
-/

namespace ExplicitRIP.Statement

theorem bit_answer : BitGoal :=
  bit_of_counter Tape.simulation machine_answer

theorem bit_rows_answer : BitRowsGoal :=
  bit_rows_of_counter Tape.simulation machine_rows_answer

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.bit_answer
#print axioms ExplicitRIP.Statement.bit_rows_answer
