import MarkingDelete

/-!
# Energy of the exceptional point restrictions

The weights may be the total squared norm at a physical point, summed
over all its auxiliary indices. Each point is charged once per marked
direction.
-/

open Finset

namespace ExplicitRIP.Marking
noncomputable section

variable {X ι : Type} [DecidableEq ι]

/-- Directions with a unique candidate line, together with the one
direction that can be marked by the weighted-line argument. -/
def special (candidates first : X → Finset ι) (x : X) : Finset ι :=
  (if (candidates x).card = 1 then candidates x else ∅) ∪ first x

lemma special_card (candidates first : X → Finset ι) (x : X) (hfirst : (first x).card ≤ 1) :
    (special candidates first x).card ≤ 2 := by
  unfold special
  apply (card_union_le _ _).trans
  split
  · omega
  · rw [card_empty]
    omega

/-- A uniform pointwise multiplicity gives the corresponding weighted
energy inequality on any family of eligible directions. -/
theorem marked_energy (S : Finset X) (D : Finset ι) (M : X → Finset ι) (w : X → ℝ)
    {k : ℕ} (hw : ∀ x ∈ S, 0 ≤ w x) (hM : ∀ x ∈ S, (M x).card ≤ k) :
    (∑ i ∈ D, ∑ x ∈ S with i ∈ M x, w x) ≤ (k : ℝ) * ∑ x ∈ S, w x := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x hx ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hsub : D.filter (fun i ↦ i ∈ M x) ⊆ M x := fun _ h ↦ (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hsub).trans (hM x hx))) (hw x hx)

/-- The first sum is over special points. The second counts recorded
ordinary points. The third counts the complement of the unrecorded
ordinary part. Taking h = 2b gives the constants in the assembly. -/
theorem exceptional_energy (S : Finset X) (D : Finset ι)
    (candidates first recorded : X → Finset ι) (w : X → ℝ) {h : ℕ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hfirst : ∀ x ∈ S, (first x).card ≤ 1)
    (hrec : ∀ x ∈ S, (recorded x).card < h) :
    let E := special candidates first
    (∑ i ∈ D, ∑ x ∈ S with i ∈ E x, w x) ≤ 2 * ∑ x ∈ S, w x ∧
    (∑ i ∈ D, ∑ x ∈ S with i ∉ E x ∧ i ∈ recorded x, w x) ≤ (h : ℝ) * ∑ x ∈ S, w x ∧
    (∑ i ∈ D, ∑ x ∈ S with ¬ (i ∉ E x ∧ i ∉ recorded x), w x) ≤
      ((h : ℝ)+2) * ∑ x ∈ S, w x := by
  intro E
  have he : ∀ x ∈ S, (E x).card ≤ 2 := fun x hx ↦ special_card _ _ x (hfirst x hx)
  have hex : ∀ x ∈ S, (recorded x \ E x).card ≤ h :=
    fun x hx ↦ (card_le_card sdiff_subset).trans (hrec x hx).le
  have hz : ∀ x ∈ S, (recorded x ∪ E x).card ≤ h+2 :=
    fun x hx ↦ (card_union_le _ _).trans (Nat.add_le_add (hrec x hx).le (he x hx))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using marked_energy S D E w hw he
  · simpa only [mem_sdiff, and_comm] using marked_energy S D (fun x ↦ recorded x \ E x) w hw hex
  · have hm := marked_energy S D (fun x ↦ recorded x ∪ E x) w hw hz
    rw [Nat.cast_add, Nat.cast_ofNat] at hm
    refine le_trans (le_of_eq ?_) hm
    refine sum_congr rfl fun i _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext x
    rw [mem_filter, mem_filter, mem_union]
    tauto

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.marked_energy
#print axioms ExplicitRIP.Marking.exceptional_energy
