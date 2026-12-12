import SlopePopularOverlap
import SlopeRatio

/-! # A simultaneous additive and multiplicative list bound

A large set of four-list pairs gives a set with both small additive
doubling and many multiplicative overlaps. The ratio-set argument then
excludes it under explicit bounds on the field and its proper subfields.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Slope
noncomputable section

open Popular

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  {N : ℕ} {W : ℝ}

/-- The dense core and its family of multiplicative translates. -/
theorem popular_sets (hN : 0 < N) (hW : 1 ≤ W)
    (A B C D : Finset F) (hA : A.card ≤ N) (hB : B.card ≤ N)
    (hC : C.card ≤ N) (hD : D.card ≤ N)
    (α β θ : F) (hα : α ≠ 0) (hβ : β ≠ 0) (hθ : θ ≠ 0)
    (hd : (N : ℝ)^2/W ≤ (fourPairs A B C D α β θ).card) :
    ∃ (S T : Finset F) (x₀ : F), x₀ ≠ 0 ∧ x₀ ∈ S ∧ 0 ∉ S ∧ T ⊆ S ∧
      (N : ℝ)/(4*W) ≤ S.card ∧ S.card ≤ N ∧
      (S.card : ℝ)/popL W ≤ T.card ∧
      (∀ x ∈ T, (S.card : ℝ)/popL W ≤ (S ∩ S.image (fun z ↦ x/x₀*z)).card) ∧
      ((S+S).card : ℝ) ≤ (popL W)^2 * S.card := by
  have hw := zero_lt_one.trans_le hW
  rw [near_sum] at hd
  have hU (b : F) (_ : b ∈ B) : near A C D α β θ b ⊆ A := filter_subset _ _
  obtain ⟨b, hb, S, hs, hsize, hgood, hcommon⟩ :=
    dense_core A B _ hU hN hw hA hB hd
  have hz : 0 ∉ S := fun h ↦ near_ne_zero (hs h) rfl
  obtain ⟨x₀, hx, T, hT, ht, hi⟩ := quotient_overlaps hθ hN hw hD S hz hsize hgood
  exact ⟨S, T, x₀, near_ne_zero (hs hx), hx, hz, hT, hsize,
    (card_le_card (hs.trans (hU b hb))).trans hA, ht, hi,
    add_bound hα hβ hN hw hC S _ hsize hcommon⟩

/-- The constant in the overlap and doubling conclusions is at least one. -/
lemma one_le_popL (hW : 1 ≤ W) : 1 ≤ popL W :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hW)

/-- The finite form of the four-list theorem. The field and subfield
assumptions are tested before the lists and the coefficients are chosen. -/
theorem FourListSizes.fourLists (h : FourListSizes F N W) : FourLists F N W := by
  intro A B C D hA hB hC hD α β θ hα hβ hθ
  by_contra! hd
  obtain ⟨S, T, x₀, hx₀, hx, hz, hsub, hs, hs', hT, hI, hadd⟩ :=
    popular_sets h.hN h.hW A B C D hA hB hC hD α β θ hα hβ hθ hd
  have hL := one_le_popL h.hW
  have hp := zero_lt_one.trans_le hL
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x₀, hx⟩)
  refine ratio_false S T x₀ (popL W) hx₀ hz hsub hL hpos hT hI hadd
    (h.hlarge.trans_le hs) ?_ ?_
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs') (by positivity)) h.hp
  · intro K hK
    have hproper := h.hsub K hK
    rw [← div_div] at hproper
    exact hproper.trans_le (div_le_div_of_nonneg_right hs hp.le)

/-- Explicit hypotheses for direct application to four sets of size at most N. -/
theorem four_lists (hN : 0 < N) (hW : 1 ≤ W)
    (hlarge : 2 * 4^4 * (popL W)^28 < (N : ℝ)/(4*W))
    (hp : 2 * 4^4 * (popL W)^20 * N < (Fintype.card F : ℝ))
    (hsub : ∀ K : Subfield F, K ≠ ⊤ → (Nat.card K : ℝ) < (N : ℝ)/(4*W*popL W))
    (A B C D : Finset F) (hA : A.card ≤ N) (hB : B.card ≤ N)
    (hC : C.card ≤ N) (hD : D.card ≤ N)
    (α β θ : F) (hα : α ≠ 0) (hβ : β ≠ 0) (hθ : θ ≠ 0) :
    ((fourPairs A B C D α β θ).card : ℝ) < (N : ℝ)^2/W :=
  (FourListSizes.fourLists ⟨hN, hW, hlarge, hp, hsub⟩) A B C D hA hB hC hD α β θ hα hβ hθ

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.popular_sets
#print axioms ExplicitRIP.Slope.FourListSizes.fourLists
#print axioms ExplicitRIP.Slope.four_lists
