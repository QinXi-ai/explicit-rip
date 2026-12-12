import MarkingSlice
import MarkingVandermonde

/-!
# Both marking procedures on one slice

The marks are selected independently of the candidate family and of
the weights in the energy estimate. The same finite set D of eligible
group labels is used throughout.
-/

open Finset
open scoped Classical

namespace ExplicitRIP.Marking

abbrev Slice (b : ℕ) (κ F : Type) := Blocks b κ F × Blocks b κ F

/-- The weighted line bound, the residual coset occupancy, and the
three energy inequalities hold simultaneously. -/
theorem mark_slice {F κ : Type} [Field F] [Fintype F] [DecidableEq F] {b R : ℕ}
    (S : Finset (Slice b κ F)) (D : Finset F) (L : Finset (F × Blocks b κ F))
    (g : F) (c : F × Blocks b κ F → ℝ) {t : ℝ}
    (hD : ∀ i ∈ L, i.1 ∈ D) (ht : 0 < t) (hc : ∀ i ∈ L, 0 ≤ c i)
    (hsum : ∑ i ∈ L, c i < t) (hb : 0 < b) (hR : 0 < R)
    (hsmall : S.card * Fintype.card F^(2*b) < R^(2*b)) :
    ∃ first recorded : Slice b κ F → Finset F,
      (∀ x, first x ⊆ D ∧ (first x).card ≤ 1) ∧
      (∀ x, recorded x ⊆ D ∧ (recorded x).card < 2*b) ∧
      (∀ x ∉ S, first x = ∅ ∧ recorded x = ∅) ∧
      (∀ i ∈ L, c i * ((S.filter (fun x ↦ onSlice g i x ∧ i.1 ∉ first x)).card : ℝ) < t) ∧
      (∀ a ∈ D, ∀ y, (S.filter (fun x ↦ x-y ∈ slopeDirection b κ g a ∧
        a ∉ recorded x)).card < R) ∧
      ∀ (C : Finset (F × Blocks b κ F)) (w : Slice b κ F → ℝ), (∀ x ∈ S, 0 ≤ w x) →
        let E := special (candidateDirections C g) first
        (∀ i ∈ C, (S.filter (fun x ↦ onSlice g i x ∧ i.1 ∉ E x)).card ≤
          (C.filter (fun j ↦ j.1 ≠ i.1)).card) ∧
        (∑ a ∈ D, ∑ x ∈ S with a ∈ E x, w x) ≤ 2 * ∑ x ∈ S, w x ∧
        (∑ a ∈ D, ∑ x ∈ S with a ∉ E x ∧ a ∈ recorded x, w x) ≤
          2*(b : ℝ) * ∑ x ∈ S, w x ∧
        (∑ a ∈ D, ∑ x ∈ S with ¬(a ∉ E x ∧ a ∉ recorded x), w x) ≤
          (2*(b : ℝ)+2) * ∑ x ∈ S, w x := by
  obtain ⟨first, hf, hf0, hcost⟩ := mark_slice_lines S D L g c hD ht hc hsum
  obtain ⟨recorded, hr, hr0, hcoset⟩ := mark_vandermonde S D g hb hR hsmall
  refine ⟨first, recorded, hf, hr, fun x hx ↦ ⟨hf0 x hx, hr0 x hx⟩, hcost,
    hcoset, ?_⟩
  intro C w hw E
  refine ⟨fun _ hi ↦ ordinary_candidate_le S C g first hi, ?_⟩
  simpa only [E, Nat.cast_mul, Nat.cast_ofNat] using
    exceptional_energy S D (candidateDirections C g) first recorded w hw
      (fun x _ ↦ (hf x).2) (fun x _ ↦ (hr x).2)

end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.mark_slice
