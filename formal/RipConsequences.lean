import RipConsequencesLimits

/-! # Consequences for both ways of prescribing a dimension -/

open Filter

namespace ExplicitRIP.RipSize

variable {α : Type*} {l : Filter α} {C : ℝ} {M n : α → ℕ}

/-- Along any family in which at least one dimension diverges, every
specified matrix with the proved bound eventually has all the conclusions. -/
theorem consequences_of_proven (hg : Tendsto M l atTop ∨ Tendsto n l atTop)
    {Ψ : ∀ i, Fin (M i) → Fin (n i) → ℂ}
    (h : ∀ᶠ i in l, Proven C (M i) (n i) (Ψ i)) :
    Limits l C M n ∧ ∀ᶠ i in l, Certified C (M i) (n i) (Ψ i) := by
  have hs := limits hg (h.mono fun _ hi ↦ hi.1)
  exact ⟨hs,(h.and hs.small).mono fun _ hi ↦ hi.1.certify hi.2⟩

/-- The dimension estimates supply a single matrix at each sufficiently
large size, with the same matrix witnessing all support and energy bounds. -/
structure Consequences {α : Type*} (l : Filter α) (C : ℝ) (M n : α → ℕ) : Prop
    extends Limits l C M n where
  matrices : ∀ᶠ i in l, ∃ Ψ, Certified C (M i) (n i) Ψ

theorem consequences (hg : Tendsto M l atTop ∨ Tendsto n l atTop)
    (h : ∀ᶠ i in l, Result C (M i) (n i)) : Consequences l C M n := by
  have hs := limits hg h
  refine ⟨hs,?_⟩
  filter_upwards [h,hs.small] with i hi he
  obtain ⟨Ψ,hΨ⟩ := hi.proven
  exact ⟨Ψ,hΨ.certify he⟩

/-- Directly accepts the two prescribed-size statements with their common
constant and preserves the perfect-square property. -/
theorem prescribed_consequences {N R : ℕ → ℕ}
    (h : ∃ C : ℝ, 0 < C ∧ (∀ᶠ M : ℕ in atTop, Result C M (N M)) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (R n) ∧ Result C (R n) n)) :
    ∃ C : ℝ, 0 < C ∧ Consequences atTop C id N ∧ Consequences atTop C R id ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (R n)) := by
  obtain ⟨C,hC,hr,hc⟩ := h
  exact ⟨C,hC,consequences (.inl tendsto_id) hr,
    consequences (.inr tendsto_id) (hc.mono fun _ h ↦ h.2),hc.mono fun _ h ↦ h.1⟩

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.consequences_of_proven
#print axioms ExplicitRIP.RipSize.consequences
#print axioms ExplicitRIP.RipSize.prescribed_consequences
