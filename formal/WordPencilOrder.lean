import PencilAlgorithmSearch

/-! # The prescribed order of finite searches -/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

open Pencils

variable {A : Type} [Zero A] (X : Listing A) (p : A → Prop) [DecidablePred p]

theorem pick_minimal {b : A} (hb : p b) : X.index (X.pick p) ≤ X.index b := by
  have hsort : X.all.Pairwise (fun u v ↦ X.index u ≤ X.index v) := by
    rw [Listing.all, List.pairwise_map]
    simpa only [Equiv.apply_symm_apply] using List.pairwise_le_finRange X.size
  have hmem := X.mem_all b
  unfold Listing.pick
  cases he : X.all.find? (fun a ↦ decide (p a)) with
  | none => exact ((List.find?_eq_none.mp he) b hmem (decide_eq_true hb)).elim
  | some a =>
    obtain ⟨_, l, r, e, h⟩ := List.find?_eq_some_iff_append.mp he
    rw [e, List.pairwise_append, List.pairwise_cons] at hsort
    rw [e, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hbl | rfl | hbr
    · have := h b hbl
      simp [hb] at this
    · exact le_rfl
    · exact hsort.2.1.1 _ hbr

/-- The fallback is part of the characterization even for an empty search. -/
theorem eq_pick_iff (a : A) :
    a = X.pick p ↔
      (p a ∨ a = 0) ∧ ∀ b, p b → p a ∧ (X.index a).val ≤ (X.index b).val := by
  by_cases hex : ∃ b, p b
  · have h := X.pick_spec p hex
    constructor
    · rintro rfl
      exact ⟨.inl h, fun _ hb ↦ ⟨h, pick_minimal X p hb⟩⟩
    · rintro ⟨_, h⟩
      obtain ⟨ha, hle⟩ := h _ (X.pick_spec p hex)
      exact X.index.injective (le_antisymm hle (pick_minimal X p ha))
  · have hn : ∀ b, ¬ p b := not_exists.mp hex
    have h0 : X.pick p = 0 := by
      unfold Listing.pick
      rw [List.find?_eq_none.mpr (fun b _ ↦ by simp [hn b])]
      rfl
    simp [h0, hn]

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.eq_pick_iff
