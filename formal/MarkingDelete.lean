import CubicBase

/-!
# Deleting points and recording directions

A cell is indexed by a direction and an auxiliary label. At each
deletion every cell through the removed point is either marked or
already small enough. A downward-closed bound then holds on the final
unmarked subset of each cell.
-/

open Finset

namespace ExplicitRIP.Marking

/-- A common deletion lemma for lines and for cosets. The admissible
marks can depend on the point. Only directions in D are tested. -/
theorem mark_by_deletion {X ι β : Type} [DecidableEq ι]
    (S : Finset X) (D : Finset ι) (eligible : X → Finset ι)
    (cell : ι → β → X → Prop) [∀ i a, DecidablePred (cell i a)]
    (good : ι → ℕ → Prop) {h : ℕ} (hh : 0 < h)
    (hzero : ∀ i ∈ D, good i 0)
    (hdown : ∀ i ∈ D, ∀ {m n : ℕ}, m ≤ n → good i n → good i m)
    (hlocal : ∀ T ⊆ S, T.Nonempty → ∃ x ∈ T, ∃ J ⊆ eligible x, J.card < h ∧
      ∀ i ∈ D, i ∉ J → ∀ a, cell i a x → good i (T.filter (cell i a)).card) :
    ∃ M : X → Finset ι, (∀ x, M x ⊆ eligible x ∧ (M x).card < h) ∧
      (∀ x ∉ S, M x = ∅) ∧
      ∀ i ∈ D, ∀ a, good i (S.filter (fun y ↦ cell i a y ∧ i ∉ M y)).card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x, hx, J, hJ, hj, hsmall⟩ := hlocal S (Subset.refl _) hs
      obtain ⟨M, hm, hout, hbound⟩ := ih (S.erase x) (erase_ssubset hx)
        (fun T hT hne ↦ hlocal T (hT.trans (erase_subset _ _)) hne)
      let M' (y : X) := if y = x then J else M y
      refine ⟨M', ?_, ?_, ?_⟩
      · intro y
        by_cases hy : y = x
        · subst y
          simpa only [M', ite_true] using And.intro hJ hj
        · simpa only [M', ite_eq_right hy] using hm y
      · intro y hy
        have hyx : y ≠ x := fun e ↦ hy (e.symm ▸ hx)
        simp only [M', ite_eq_right hyx]
        exact hout y (fun h ↦ hy (mem_erase.mp h).2)
      · intro i hi a
        by_cases ha : cell i a x ∧ i ∉ J
        · refine hdown i hi (card_le_card ?_) (hsmall i hi ha.2 a ha.1)
          intro y hy
          obtain ⟨hy, hcell, -⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hy, hcell⟩
        refine hdown i hi (card_le_card ?_) (hbound i hi a)
        intro y hy
        obtain ⟨hy, hcell, hmiss⟩ := mem_filter.mp hy
        have hyx : y ≠ x := by
          intro e
          subst y
          exact ha ⟨hcell, by simpa only [M', ite_true] using hmiss⟩
        simp only [M', ite_eq_right hyx] at hmiss
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hy⟩, hcell, hmiss⟩
    · rw [not_nonempty_iff_eq_empty.mp hs]
      refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, by simpa using hh⟩, fun _ _ ↦ rfl, ?_⟩
      intro i hi a
      simpa using hzero i hi

end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.mark_by_deletion
