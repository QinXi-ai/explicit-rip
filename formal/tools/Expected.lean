import BitStatement
import MinskyRowsStatement
import BaseOrder

/-! Reference propositions for the exported theorems.

The three TM2 goals and the two counter-machine goals are definitions
exported directly from their specifications. The quantitative theorem also mentions
the programs and orders from BaseOrder. This file imports neither
the machine implementations nor RipSolution. The identity function
stores the quantitative proposition in the binder type. In a
Prop-valued definition Lean would lift numeral instance proofs from
the body into fresh auxiliary declarations.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Statement

namespace RipCheck

theorem expected (claim :
  (2/3:ℝ) < 640077/960100 ∧
  Dyadic (Algorithm.rows multiplier) fromColumns ∧
  Dyadic (Slow.rows multiplier) Slow.fromColumns ∧
  ∃ C : ℝ, 0 < C ∧
    Guarantee Real.log C id (columns multiplier) order fromRows ∧
    Guarantee Real.log C (Algorithm.rows multiplier) id order fromColumns ∧
    Guarantee (Real.log ∘ Real.log) C id (Slow.columns multiplier) Slow.order Slow.fromRows ∧
    Guarantee (Real.log ∘ Real.log) C (Slow.rows multiplier) id Slow.order Slow.fromColumns) :
    type_of% claim :=
  claim

end RipCheck
