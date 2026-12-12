import PlanExists
import PlanPair
import PlanMain
import RipAlgorithmSizes

/-!
# Flat restricted isometries beyond exponent two thirds

The proof applies to the concrete tensor columns associated with *any*
data satisfying the finite construction hypotheses.  There are no
hypotheses in the last theorem. Its row and column counts are computed
on integers. The conclusion about arithmetic complexity of constructing
entries is separate from this analytic statement.
-/

open Filter Finset ExplicitRIP.SignList

namespace ExplicitRIP.RipSize
noncomputable section

namespace Data

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

/-- The frame and the colors have already been chosen when I and f are given.
The same support-dependent plan works for every f supported in I. -/
theorem cross_bound (hc : 0 < c) : d.contact_bound := by
  refine d.of_plan fun I hI ↦ ?_
  obtain ⟨P⟩ := d.plan_exists I hI
  exact fun f hf ↦ ⟨P,P.all_pairs f hf,P.main_bound f hc⟩

/-- This is the precise matrix in the construction, before the final
Walsh tensor, copies, row truncation and column restriction. -/
def actual : RowIndex F ι j E → ColIndex F ι j E → ℂ :=
  d.frame.columns (modulated d.colors.matrix d.label d.u)

theorem actual_rip (hc : 0 < c) :
    FlatRIP d.actual (baseK E) (assemblyBudget c j) := by
  have hr := d.frame.flat_rip_of_contacts d.colors.matrix d.label d.u
    (T₀ := (T E : ℝ)) (by rw [d.hι]) d.flat d.localBounds (k := baseK E)
    (err := crossBudget c j) (d.cross_bound hc)
  refine hr.mono le_rfl (le_of_eq ?_)
  rw [SignTest.gramCut, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    assemblyBudget, gramCost, mF, crossBudget]
  ring

end Data

theorem assemble (c : ℝ) (hc : 0 < c) (j E : ℕ) (s : Sources c j E) : Assembled c j E := by
  obtain ⟨F,_,_,_,_,_,ι,_,_,⟨d⟩⟩ := s.data
  exact (d.actual_rip hc).to_fin d.row_card d.col_card.ge

/-- A single constant works for both prescribed dimensions. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ M : ℕ in atTop, Result C M (Algorithm.columns Algorithm.multiplier M)) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (Algorithm.rows Algorithm.multiplier n) ∧
        Result C (Algorithm.rows Algorithm.multiplier n) n) :=
  Algorithm.of_assembly fun c hc ↦ Eventually.of_forall (assemble c hc)

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Data.cross_bound
#print axioms ExplicitRIP.RipSize.Data.actual_rip
#print axioms ExplicitRIP.RipSize.assemble
#print axioms ExplicitRIP.RipSize.uniform
