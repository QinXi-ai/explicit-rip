import RipBudgetsSamplers
import RipBudgetsTotal
import SignListFrameExists

/-! # A common choice of the actual finite-dimensional data -/

open ExplicitRIP.SignList ExplicitRIP.Geometry ExplicitRIP.SignTest

namespace ExplicitRIP.RipSize
noncomputable section

abbrev BatchIndex (j : ℕ) := Fin (batch j)
abbrev ScalarRow (j : ℕ) := Fin (h j)
abbrev SeedRow (j : ℕ) := BatchIndex j → FirstSeed j
abbrev InputIndex (j : ℕ) := Fin ((K j)^(batch j - 1))
abbrev MaskRow (j : ℕ) := Fin (NF j)
abbrev BlockIndex (j : ℕ) := Fin (rF j)
abbrev FrameIndex (j : ℕ) := InputIndex j × BlockIndex j
abbrev FrameAt (F : Type) (j : ℕ) :=
  FrameData F (BatchIndex j) (BatchIndex j) (ScalarRow j) (FirstSeed j)
    (SeedRow j) (InputIndex j) (MaskRow j) (SecondSeed j) (BlockIndex j) (ell j)

instance (j : ℕ) : NeZero (K j) := ⟨(Nat.pow_pos (batch_pos j)).ne'⟩
instance (j : ℕ) : NeZero (L j) := ⟨(Nat.pow_pos (batch_pos j)).ne'⟩
instance (j E : ℕ) : NeZero (H₁ j E) := ⟨by unfold H₁; positivity⟩
instance (j E : ℕ) : NeZero (H₂ j E) := ⟨by unfold H₂; positivity⟩

variable {F ι : Type} {j E : ℕ} {c : ℝ}

theorem frame_at (e : F ≃ BatchIndex j × BatchIndex j) (hj : 4 ≤ j) :
    ∃ D : FrameAt F j, D.e = e := by
  refine FrameData.exists_for e hj (Fintype.card_fin _) (Fintype.card_fin _)
    (Fintype.card_fin _) (Fintype.card_fin _) ?_ ?_ (Fintype.card_fin _) (Fintype.card_fin _) ?_
  · rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  · rw [Fintype.card_fin]
    exact NF_size j
  · rw [Fintype.card_fin]
    exact add_le_add le_rfl (log_le_clog _ (Nat.pow_pos (batch_pos j)))

/-- All objects used in the actual columns. Each choice precedes the support,
coefficient vector, line labels, lists and marks in the proof. -/
structure Data (F ι : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype ι] [DecidableEq ι] (c : ℝ) (j E : ℕ) where
  admissible : Admissible j E
  hF : Fintype.card F = Q j
  hι : Fintype.card ι = T E
  frame : FrameAt F j
  colors : Colors F c j E
  /-- This order may depend on the group. The entry algorithm supplies
  the values on the Vandermonde basis, in binary mixed-radix order. -/
  frequencyIndex : ∀ g : F, Freq (dirSpace (admissible.coordinates F) g) ≃ Alphabet j E
  u : Free F (m j E) → ι → EuclideanSpace ℂ ι
  flat : Cubic.RealFlat (T E : ℝ) u
  localBounds : Walsh.LocalBounds (T E : ℝ) u

theorem Sources.data_for [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    (s : Sources c j E) (hF : Fintype.card F = Q j)
    (e : F ≃ BatchIndex j × BatchIndex j) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (d : Data F ι c j E), d.frame.e = e := by
  obtain ⟨D,hD⟩ := frame_at e s.admissible.level
  obtain ⟨z⟩ := s.colors hF
  obtain ⟨ι,_,_,_,hi,u,hflat,hlocal⟩ := s.modulation F hF
  exact ⟨ι, inferInstance, inferInstance,
    ⟨s.admissible,hF,hi,D,z,s.admissible.freqEquiv hF,u,hflat,hlocal⟩, hD⟩

theorem Sources.data (s : Sources c j E) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (_ : Algebra (ZMod 2) F) (_ : CharP F 2)
      (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Nonempty (Data F ι c j E) := by
  obtain ⟨F,_,_,_,_,_,hF⟩ := s.admissible.scalar_field
  let e : F ≃ BatchIndex j × BatchIndex j := Fintype.equivOfCardEq
    (by rw [hF, Q, sq, Fintype.card_prod, Fintype.card_fin])
  obtain ⟨ι,_,_,d,_⟩ := s.data_for hF e
  exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    ι,inferInstance,inferInstance,⟨d⟩⟩

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.frame_at
#print axioms ExplicitRIP.RipSize.Sources.data_for
#print axioms ExplicitRIP.RipSize.Sources.data
