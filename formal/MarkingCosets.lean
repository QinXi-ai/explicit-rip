import MarkingWalk

/-!
# Marking occupied cosets

Only points in S can carry marks. The eligible directions D may be any
subset of a larger family. The bound is for every coset, including those
whose chosen representative is outside S.
-/

open Finset
open scoped Classical

namespace ExplicitRIP.Marking
noncomputable section

variable {V ι : Type} [AddCommGroup V]

lemma cosetPoints_eq (S : Finset V) (U : AddSubgroup V) {x y : V} (h : x-y ∈ U) :
    cosetPoints S U x = cosetPoints S U y := by
  ext z
  simp only [mem_cosetPoints]
  refine and_congr_right fun _ ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · simpa only [sub_add_sub_cancel] using U.add_mem hz h
  · simpa only [sub_sub_sub_cancel_right] using U.sub_mem hz h

/-- Every nonempty subset admits a point with fewer than h occupied
directions. The size hypothesis uses an upper bound Q on the count of
eligible directions. -/
lemma light_coset_point (S : Finset V) (D : Finset ι) (U : ι → AddSubgroup V)
    {h Q R : ℕ} (hQ : D.card ≤ Q) (hsmall : S.card * Q^h < R^h)
    (hdir : IndependentDirections D U h) {T : Finset V} (hT : T ⊆ S) (hne : T.Nonempty) :
    ∃ x ∈ T, (occupied T D U R x).card < h := by
  by_contra! hmin
  have hlo := walk_count T D U hne hdir hmin
  exact hsmall.not_ge (hlo.trans (Nat.mul_le_mul (card_le_card hT) (Nat.pow_le_pow_left hQ h)))

/-- Fewer than h marks per point suffice to leave strictly fewer than R
unmarked points in every coset of every eligible direction. -/
theorem mark_cosets [DecidableEq ι] (S : Finset V) (D : Finset ι) (U : ι → AddSubgroup V)
    {h Q R : ℕ} (hh : 0 < h) (hR : 0 < R) (hQ : D.card ≤ Q)
    (hsmall : S.card * Q^h < R^h) (hdir : IndependentDirections D U h) :
    ∃ M : V → Finset ι, (∀ x, M x ⊆ D ∧ (M x).card < h) ∧
      (∀ x ∉ S, M x = ∅) ∧
      ∀ i ∈ D, ∀ y : V, (S.filter (fun x ↦ x-y ∈ U i ∧ i ∉ M x)).card < R := by
  refine mark_by_deletion S D (fun _ ↦ D) (fun i y x ↦ x-y ∈ U i)
    (fun _ n ↦ n < R) hh (fun _ _ ↦ hR) (fun _ _ _ _ h h' ↦ h.trans_lt h') ?_
  intro T hT hne
  obtain ⟨x, hx, hlight⟩ := light_coset_point S D U hQ hsmall hdir hT hne
  refine ⟨x, hx, occupied T D U R x, filter_subset _ _, hlight, ?_⟩
  intro i hi hmiss y hxy
  change (cosetPoints T (U i) y).card < R
  rw [← cosetPoints_eq T _ hxy]
  exact lt_of_not_ge (fun h ↦ hmiss (mem_filter.mpr ⟨hi, h⟩))

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.light_coset_point
#print axioms ExplicitRIP.Marking.mark_cosets
