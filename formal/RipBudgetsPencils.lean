import RipBudgetsDirections

/-! # The symmetric pencils with fixed finite color labels -/

open Finset ExplicitRIP.Slope ExplicitRIP.Color ExplicitRIP.Geometry
open ExplicitRIP.LineLists ExplicitRIP.Interpolation
open scoped Matrix

namespace ExplicitRIP.RipSize
noncomputable section

lemma gamma_eq : projectionGamma = targetLoss := by norm_num [projectionGamma,targetLoss]

lemma relabel_projection {V X Y : Type} [AddCommGroup V] [DecidableEq V] [Fintype X] [Fintype Y]
    {B : Y → V → V} {budget : ℕ → ℝ} (e : X ≃ Y) (h : Projection B budget (projectionCap Y)) :
    Projection (fun x ↦ B (e x)) budget (projectionCap X) := by
  intro f S hs D hd
  have hl : (↑(∑ y, (D (e.symm y)).card) : ℝ) ≤ budget S.card := by
    rw [e.symm.sum_comp (fun x ↦ (D x).card)]
    exact hd
  have hh := h f S hs (fun y ↦ D (e.symm y)) hl
  rw [← e.sum_comp, projectionCap, ← Fintype.card_congr e] at hh
  simpa only [e.symm_apply_apply, projectionCap] using hh

/-- A pencil already in the projection format used by the list algorithm. -/
structure PencilData (F Y : Type) [Field F] [DecidableEq F] [Fintype Y] (j E : ℕ) where
  M : Y → Mtx F (m j E)
  symm : ∀ y, (M y).IsSymm
  project : ∀ t : F, t ≠ 0 →
    Projection (fun c y ↦ t⁻¹ • (M c *ᵥ y)) (projectionBudget (T E : ℝ)) (projectionCap Y)

variable {F Y : Type} [Field F] [Fintype F] [DecidableEq F] {j E : ℕ} {c : ℝ}

omit [Field F] [DecidableEq F] in
lemma Admissible.V_size (a : Admissible j E) (hF : Fintype.card F = Q j) :
    (Fintype.card (V F (m j E)) : ℝ) = (T E : ℝ)^3200 := by
  rw [a.V_card hF, q_eq, Nat.cast_pow]

theorem Admissible.pencil [Fintype Y] (a : Admissible j E) (hF : Fintype.card F = Q j)
    {l : ℕ} (hY : Fintype.card Y = 2^l) (hp : Pencil F (m j E) l) :
    Nonempty (PencilData F Y j E) := by
  classical
  obtain ⟨X,_,_,_,hx,B,hb,ht⟩ := hp
  let e : Y ≃ X := Fintype.equivOfCardEq (hY.trans hx.symm)
  have hq : (T E : ℝ)^3200 = (Fintype.card F : ℝ)^(m j E) := by
    rw [← a.V_size hF, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine ⟨fun y ↦ B (e y), fun y ↦ hb _, ?_⟩
  intro t ht'
  refine relabel_projection (B := fun x y ↦ t⁻¹ • (B x *ᵥ y)) e ?_
  intro f S hs D hd
  have hpX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpS : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hu := (div_le_iff₀ (mul_pos hpX hpS)).mp (ht _ (T_pos E).le hq f t ht' S hs D hd)
  refine hu.trans_eq ?_
  rw [projectionCap, gamma_eq, sub_eq_add_neg, Real.rpow_add hpX, Real.rpow_one]
  ring

abbrev FirstColor (j E : ℕ) := Fin (H₁ j E)
abbrev SecondColor (j E : ℕ) := Fin (H₂ j E)

theorem Sources.pencil_pair (s : Sources c j E) (hF : Fintype.card F = Q j) :
    Nonempty (PencilData F (FirstColor j E) j E) ∧
      Nonempty (PencilData F (SecondColor j E) j E) := by
  obtain ⟨p,q⟩ := s.pencils F hF
  exact ⟨s.admissible.pencil hF (Fintype.card_fin _) p,
    s.admissible.pencil hF (Fintype.card_fin _) q⟩

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.relabel_projection
#print axioms ExplicitRIP.RipSize.Sources.pencil_pair
