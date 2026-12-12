import ExplicitRip
import RipConsequences

/-! # Unconditional consequences of the two prescribed-size conclusions -/

open Filter

namespace ExplicitRIP.RipSize

/-- The same constant controls both prescriptions. Expansion, the vanishing
row-to-column ratio and the vanishing distortion are part of Consequences.
Each matrix from its matrices field has unit columns and the two-sided
bounds for all sparse complex coefficient vectors. -/
theorem uniform_consequences :
    ∃ C : ℝ, 0 < C ∧
      Consequences atTop C id (Algorithm.columns Algorithm.multiplier) ∧
      Consequences atTop C (Algorithm.rows Algorithm.multiplier) id ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (Algorithm.rows Algorithm.multiplier n)) :=
  prescribed_consequences uniform

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.uniform_consequences
