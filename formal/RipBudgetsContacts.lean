import RipBudgetsUse
import RipBudgetsBase
import SignListContact

/-! # From the ordered contact sum to both prescribed sizes -/

open Finset Filter ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.SignTest

namespace ExplicitRIP.RipSize
noncomputable section

abbrev RowIndex (F ι : Type) (j E : ℕ) :=
  (ScalarRow j × SeedRow j × MaskRow j) × Atom F (m j E) ι

abbrev ColIndex (F ι : Type) (j E : ℕ) :=
  F × FirstSeed j × SecondSeed j × Atom F (m j E) ι × FrameIndex j

def crossBudget (c : ℝ) (j : ℕ) := special c j + Q j * ordinary c j + 32/(4 : ℝ)^j

namespace Data

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {j E : ℕ} {c : ℝ} (d : Data F ι c j E)

include d in
lemma atom_card : Fintype.card (Atom F (m j E) ι) = q E ^ 3 * T E := by
  rw [Fintype.card_prod, d.hι, Fintype.card_prod, Fintype.card_prod, d.admissible.V_card d.hF]
  ring

include d in
lemma row_card : Fintype.card (RowIndex F ι j E) = 2^rowBits j E := by
  rw [Fintype.card_prod, d.atom_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← rows, T₀]
  ac_rfl

include d in
lemma col_card : Fintype.card (ColIndex F ι j E) = 2^colBits j E := by
  rw [Fintype.card_prod, d.hF, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    d.atom_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, ← cols, G, R]
  ac_rfl

/-- The only cross-term inequality used by the reduction. -/
def contact_bound : Prop :=
  ∀ f : F → FirstSeed j → SecondSeed j → Signal F (m j E) ι (FrameIndex j),
    (∀ a s τ, ∃ I : Finset (Atom F (m j E) ι), I.card ≤ baseK E ∧ active I (f a s τ)) →
    ‖∑ g, ∑ a with d.frame.batch a ≠ d.frame.batch g, ∑ s, ∑ τ, ∑ r, ∑ σ,
      (d.frame.contact d.colors.matrix d.label d.u a s τ g r σ).full (f a s τ) (f g r σ)‖ ≤
      crossBudget c j * ∑ a, ∑ s, ∑ τ, signalEn (f a s τ)

theorem sound_of_batch_ne {a g : F} (hag : d.frame.batch a ≠ d.frame.batch g)
    (s : FirstSeed j) (τ : SecondSeed j) (r : FirstSeed j) (σ : SecondSeed j) :
    Sound (d.frame.contact d.colors.matrix d.label d.u a s τ g r σ) (T E : ℝ) :=
  d.frame.contact_sound _ _ _ (T_pos E) (d.admissible.V_size d.hF) d.colors.symmetric
    d.localBounds hag s τ r σ

theorem assembled [CharP F 2] (hc : d.contact_bound) : Assembled c j E := by
  have hr := d.frame.flat_rip_of_contacts d.colors.matrix d.label d.u
    (T₀ := (T E : ℝ)) (by rw [d.hι]) d.flat d.localBounds (k := baseK E)
    (err := crossBudget c j) hc
  have hg : 4/3 * gramCut (MaskRow j) (SecondSeed j × BlockIndex j) + crossBudget c j =
      assemblyBudget c j := by
    rw [gramCut, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      assemblyBudget, gramCost, mF, crossBudget]
    ring
  rw [hg] at hr
  exact hr.to_fin d.row_card d.col_card.ge

end Data

/-- This final implication uses the uniform choices above. -/
theorem sizes_of_contacts
    (h : ∀ (c : ℝ), 0 < c → ∀ᶠ j : ℕ in atTop, ∀ E : ℕ,
      ∀ {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
        [CharP F 2] [Fintype ι] [DecidableEq ι], ∀ d : Data F ι c j E, d.contact_bound) :
    ∃ C : ℝ, 0 < C ∧ (∀ᶠ M : ℕ in atTop, ∃ n : ℕ, Result C M n) ∧
      (∀ᶠ n : ℕ in atTop, ∃ M : ℕ, IsSquare M ∧ Result C M n) := by
  apply sizes_of_assembly
  intro c hc
  filter_upwards [h c hc] with j hj E hs
  obtain ⟨F,_,_,_,_,_,ι,_,_,⟨d⟩⟩ := hs.data
  exact d.assembled (hj E d)

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Data.row_card
#print axioms ExplicitRIP.RipSize.Data.col_card
#print axioms ExplicitRIP.RipSize.Data.assembled
#print axioms ExplicitRIP.RipSize.sizes_of_contacts
