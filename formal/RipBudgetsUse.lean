import RipBudgetsData

/-! # The interfaces for the common batch, projection lists and samplers -/

open ExplicitRIP.Geometry ExplicitRIP.LineLists
open scoped Classical Matrix

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {j E : ℕ} {c : ℝ} (d : Data F ι c j E)

abbrev directions (g : F) := dirSpace (d.admissible.coordinates F) g
abbrev frequencies (g : F) : Freq (d.directions g) ≃ Alphabet j E :=
  d.frequencyIndex g
abbrev batchSum (t : BatchIndex j) := batchSpace (d.admissible.coordinates F) d.frame.e t
abbrev label := d.colors.label d.admissible d.frequencyIndex

theorem dir_card (g : F) : Fintype.card (d.directions g) = U j E :=
  d.admissible.dir_size d.hF g

theorem dir_in (g : F) : d.directions g ≤ d.batchSum (d.frame.batch g) :=
  dir_le_batch _ _ _

theorem batch_card (t : BatchIndex j) : Fintype.card (d.batchSum t) ≤ W j E := by
  exact d.admissible.batch_size d.hF d.frame.e (Fintype.card_fin _) t

theorem batch_add_card (t : BatchIndex j) :
    Fintype.card (d.batchSum t).toAddSubgroup ≤ W j E := by
  rw [← Nat.card_eq_fintype_card]
  have h := d.batch_card t
  rw [← Nat.card_eq_fintype_card] at h
  exact h

theorem label_eq (g : F) (s : FirstSeed j) (τ : SecondSeed j) (x : V F (m j E)) :
    d.label g s τ x =
      (d.colors.Z₁ s (d.frequencies g (resFreq (d.directions g) x)), d.colors.Z₂ τ x) := rfl

include d in
theorem projection_gap :
    (Fintype.card (SecondColor j E) : ℝ) ≤
      (Fintype.card (FirstColor j E) : ℝ)^(2*Interpolation.projectionGamma) := by
  rw [Fintype.card_fin, Fintype.card_fin, gamma_eq]
  exact d.admissible.relative_alphabet

/-- The deletion procedure runs on the actual batch sum and every allowed
family of tags and heavy labels, producing the two sampler-sized lists. -/
theorem lists {I : Type} [Fintype I] (hi : Fintype.card I ≤ A j E)
    (k : BatchIndex j) {t : F} (ht : t ≠ 0)
    (Γ : Finset (V F (m j E) × V F (m j E)))
    (eligible : I → Finset (V F (m j E) × V F (m j E)))
    (heavy : I → FirstColor j E → SecondColor j E → Finset (V F (m j E)))
    (f : V F (m j E) → V F (m j E))
    (hM : ∀ i x y, (heavy i x y).card ≤ heavyMax E) :
    ∃ J₁ J₂, Valid (d.batchSum k).toAddSubgroup Γ eligible heavy f
      (fun x y ↦ t⁻¹ • (d.colors.P₁.M x *ᵥ y)) (fun x y ↦ t⁻¹ • (d.colors.P₂.M x *ᵥ y))
      (pop E) (samplerCap (FirstColor j E)) (samplerCap (SecondColor j E)) J₁ J₂ := by
  obtain ⟨J₁,J₂,hJ⟩ := projection_lists Γ eligible heavy f _ _ hM (pop_pos E)
    (d.admissible.list₁.fits (Fintype.card_fin _).le hi (d.batch_add_card k))
    (d.admissible.list₂.fits (Fintype.card_fin _).le hi (d.batch_add_card k))
    (d.colors.P₁.project t ht) (d.colors.P₂.project t ht)
  exact ⟨J₁,J₂,hJ.sampler d.projection_gap⟩

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.dir_in
#print axioms ExplicitRIP.RipSize.Data.lists
