import WordFrameCode
import WordFrameFirst
import WordFrameSecond

/-! # Fixed tables selected independently of every entry query -/

open ExplicitRIP.SignList ExplicitRIP.SignTest ExplicitRIP.SignAlgorithm
open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

namespace FrameSearch

abbrev First (j : ℕ) := BatchIndex j × FirstSeed j → Bool
abbrev Second (j : ℕ) := FrameGroupIndex j → Seeds (MaskRow j) (SecondSeed j) (BlockIndex j)

def level (j : ℕ) := 1 + Nat.clog 2 (L j)

lemma passesAt (j : ℕ) (hj : 4 ≤ j) (σ : Second j) :
    passes (level j) σ ↔ FamilyTests (ell j) (fun g ↦ seed (σ g)) := by
  rw [show ell j = ((level j : ℕ) : ℝ) by simp [level,ell]]
  have : NeZero (rF j) := ⟨(Nat.pow_pos (batch_pos j)).ne'⟩
  have : NeZero (NF j) := ⟨by unfold NF; positivity⟩
  apply passes_iff
  have h : 2^160 ≤ batch j := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  exact scale_rows h (NF_size j)

theorem hasSecond (j : ℕ) (hj : 4 ≤ j) : ∃ σ : Second j, passes (level j) σ :=
  ⟨secondTable j,(passesAt j hj _).mpr (secondTable_pass j hj)⟩

end FrameSearch

open FrameSearch

/-- The minimum word among all first-stage minimizers, and the
minimum word passing every second-stage test, both chosen at level j.
The fallback only applies outside the certified range. -/
noncomputable def chosenFrameTables (j : ℕ) : FrameTables j where
  first := pick (best (walshLabel j)) (exists_best (walshLabel j))
  second := if hj : 4 ≤ j then pick (passes (level j)) (hasSecond j hj)
    else fun _ _ _ ↦ false

theorem chosenFirst_pass (j : ℕ) :
    TotalList (entry (walsh (walshLabel j)) (chosenFrameTables j).first) := by
  refine best_total _ (pick_spec _ (exists_best (walshLabel j))).1 ?_
  rw [Fintype.card_fin,Fintype.card_fin,K]
  exact Nat.le_self_pow (by decide) _

theorem chosenSecond_pass (j : ℕ) (hj : 4 ≤ j) :
    FamilyTests (ell j) (fun g ↦ seed ((chosenFrameTables j).second g)) := by
  rw [← passesAt j hj]
  simp only [chosenFrameTables,dite_eq_left hj]
  exact (pick_spec _ _).1

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.chosenFirst_pass
#print axioms ExplicitRIP.Bounded.chosenSecond_pass
