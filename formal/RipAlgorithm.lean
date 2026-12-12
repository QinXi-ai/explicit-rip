import RipAlgorithmBounds
import RipAlgorithmParameters
import RipBudgetsContacts

/-! # The dimension algorithm and the explicit scalar-field choice

Only the prescribed dimension is supplied to the integer functions. The
remaining frame, color and modulation data in the result are existential.
-/

open Filter

namespace ExplicitRIP.RipSize.Algorithm

/-- The cross-term estimate is needed only over the fixed binary field with
its fixed batch order. This conclusion gives the actual dimension functions. -/
theorem of_contacts
    (h : ∀ (c : ℝ), 0 < c → ∀ᶠ j : ℕ in atTop, ∀ E : ℕ,
      ∀ [NeZero j] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Data (Scalar j) ι c j E),
        d.frame.e = batches j → d.contact_bound) :
    ∃ C : ℝ, 0 < C ∧ (∀ᶠ M : ℕ in atTop, Result C M (columns multiplier M)) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧ Result C (rows multiplier n) n) := by
  apply of_assembly
  intro c hc
  filter_upwards [h c hc] with j hj E hs
  let : NeZero j := ⟨hs.admissible.pos.ne'⟩
  obtain ⟨ι,_,_,d,he,_⟩ := data hs
  exact d.assembled (hj E d he)

/-- Both algorithms use the same base family and the same constant. -/
theorem of_uniform_contacts
    (h : ∀ (c : ℝ), 0 < c → ∀ᶠ j : ℕ in atTop, ∀ E : ℕ,
      ∀ {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        [CharP F 2] [Fintype ι] [DecidableEq ι], ∀ d : Data F ι c j E, d.contact_bound) :
    ∃ C : ℝ, 0 < C ∧ (∀ᶠ M : ℕ in atTop, Result C M (columns multiplier M)) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧ Result C (rows multiplier n) n) := by
  apply of_contacts
  intro c hc
  filter_upwards [h c hc] with j hj E _ ι _ _ d _
  exact hj E d

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.of_contacts
#print axioms ExplicitRIP.RipSize.Algorithm.of_uniform_contacts
