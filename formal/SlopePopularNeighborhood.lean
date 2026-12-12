import SlopePopularIncidence

/-! # A large neighborhood with many common partners

We call a pair good when it has many common neighbors. This single
condition supplies both the additive and the multiplicative representations
later. The total contribution from the remaining pairs is small by counting
the same triples in the opposite order.
-/

open Finset

namespace ExplicitRIP.Slope.Popular
noncomputable section

variable {X Y : Type} [DecidableEq X] {N : ℕ} {W : ℝ}

def threshold (N : ℕ) (W : ℝ) : ℝ := N/(32*W^2)

abbrev Good (B : Finset Y) (U : Y → Finset X) (N : ℕ) (W : ℝ) (x y : X) : Prop :=
  threshold N W ≤ ((common B U x y).card : ℝ)

def bad (P : X → X → Prop) [DecidableRel P] (V : Finset X) : ℝ :=
  ∑ x ∈ V, ((V.filter fun y ↦ ¬ P x y).card : ℝ)

private lemma bad_total (A : Finset X) (B : Finset Y) (U : Y → Finset X)
    (hU : ∀ b ∈ B, U b ⊆ A) (hA : A.card ≤ N) (hW : 0 < W) :
    (∑ b ∈ B, bad (Good B U N W) (U b)) ≤ (N : ℝ) * (N/W)^2/32 := by
  have hτ : 0 ≤ threshold N W := by unfold threshold; positivity
  unfold bad
  rw [count_pairs A B U hU (fun x y ↦ ¬ Good B U N W x y)]
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, threshold N W := by
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      split
      · rename_i h
        exact le_of_not_ge h
      · exact hτ
    _ = threshold N W * (A.card : ℝ)^2 := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ threshold N W * (N : ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hA) _) hτ
    _ = _ := by unfold threshold; ring

omit [DecidableEq X] in
private lemma dense_moment (B : Finset Y) (U : Y → Finset X)
    (hN : 0 < N) (hW : 0 < W) (hB : B.card ≤ N)
    (hd : (N : ℝ)^2/W ≤ ∑ b ∈ B, ((U b).card : ℝ)) :
    (N : ℝ) * (N/W)^2 ≤ ∑ b ∈ B, ((U b).card : ℝ)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) by exact_mod_cast hN)
  calc
    _ = ((N : ℝ)^2/W)^2 := by ring
    _ ≤ (∑ b ∈ B, ((U b).card : ℝ))^2 := pow_le_pow_left₀ (by positivity) hd _
    _ ≤ _ := (card_cauchy B U).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity))

/-- Some neighborhood has at least half the average target size and at
most a sixteenth of its ordered pairs are bad. -/
lemma neighborhood (A : Finset X) (B : Finset Y) (U : Y → Finset X)
    (hU : ∀ b ∈ B, U b ⊆ A)
    (hN : 0 < N) (hW : 0 < W) (hA : A.card ≤ N) (hB : B.card ≤ N)
    (hd : (N : ℝ)^2/W ≤ ∑ b ∈ B, ((U b).card : ℝ)) :
    ∃ b ∈ B, (N : ℝ)/W/2 ≤ (U b).card ∧
      bad (Good B U N W) (U b) ≤ ((U b).card : ℝ)^2/16 := by
  have hm := dense_moment B U hN hW hB hd
  have hb := bad_total A B U hU hA hW
  by_contra! h
  have hpoint (b) (hb' : b ∈ B) :
      ((U b).card : ℝ)^2 ≤ ((N : ℝ)/W/2)^2 + 16 * bad (Good B U N W) (U b) := by
    by_cases hbig : (N : ℝ)/W/2 ≤ (U b).card
    · linarith only [h b hb' hbig, sq_nonneg ((N : ℝ)/W/2)]
    · exact (pow_le_pow_left₀ (by positivity) (le_of_not_ge hbig) _).trans
        (le_add_of_nonneg_right (by unfold bad; positivity))
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum
  have hsmall := mul_le_mul_of_nonneg_right
    (show (B.card : ℝ) ≤ N by exact_mod_cast hB) (sq_nonneg ((N : ℝ)/W/2))
  have hp : 0 < (N : ℝ) * (N/W)^2 := by positivity
  linarith only [hm, hb, hsum, hsmall, hp]

omit [DecidableEq X] in
private lemma prune (V : Finset X) (P : X → X → Prop) [DecidableRel P]
    (hV : 0 < (V.card : ℝ)) (hb : bad P V ≤ (V.card : ℝ)^2/16) :
    ∃ S ⊆ V, 3 * (V.card : ℝ)/4 ≤ S.card ∧
      ∀ x ∈ S, ((V.filter fun y ↦ ¬ P x y).card : ℝ) ≤ V.card/4 := by
  let d := fun x ↦ ((V.filter fun y ↦ ¬ P x y).card : ℝ)
  let S := V.filter fun x ↦ d x ≤ (V.card : ℝ)/4
  refine ⟨S, filter_subset _ _, ?_, fun x hx ↦ (mem_filter.mp hx).2⟩
  have hpoint (x : X) (_ : x ∈ V) :
      (V.card : ℝ) ≤ (if d x ≤ (V.card : ℝ)/4 then (V.card : ℝ) else 0) + 4*d x := by
    split
    · exact le_add_of_nonneg_right (by unfold d; positivity)
    · rename_i h
      linarith only [h]
  have hsum := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
    ← mul_sum] at hsum
  change (V.card : ℝ) * V.card ≤ S.card * (V.card : ℝ) + 4*bad P V at hsum
  apply le_of_mul_le_mul_right _ hV
  linarith only [hsum, hb]

private lemma partners (V S : Finset X) (P : X → X → Prop) [DecidableRel P]
    (hs : S ⊆ V) (hsize : 3*(V.card : ℝ)/4 ≤ S.card)
    (hd : ∀ x ∈ S, ((V.filter fun y ↦ ¬ P x y).card : ℝ) ≤ V.card/4) :
    (∀ x ∈ S, (S.card : ℝ)/2 ≤ (S.filter (P x)).card) ∧
    (∀ x ∈ S, ∀ y ∈ S, (S.card : ℝ)/2 ≤ (V.filter fun z ↦ P x z ∧ P y z).card) := by
  have partition (U : Finset X) (x : X) :
      ((U.filter (P x)).card : ℝ) + (U.filter fun y ↦ ¬ P x y).card = U.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := U) (P x)
  constructor
  · intro x hx
    have hc : ((S.filter fun y ↦ ¬ P x y).card : ℝ) ≤ (V.filter fun y ↦ ¬ P x y).card := by
      exact_mod_cast card_le_card (filter_subset_filter (fun y ↦ ¬ P x y) hs)
    linarith only [partition S x, hc, hd x hx, hsize, Nat.cast_nonneg (α := ℝ) V.card]
  · intro x hx y hy
    let U := V.filter (P x)
    let T := V.filter (P y)
    have hi : (V.filter fun z ↦ P x z ∧ P y z) = U ∩ T := by
      ext z
      simp [U, T, and_assoc, and_left_comm]
    have hu : ((U ∪ T).card : ℝ) ≤ V.card := by
      exact_mod_cast card_le_card (union_subset (filter_subset (P x) V) (filter_subset (P y) V))
    have he : ((U ∩ T).card : ℝ) + (U ∪ T).card = U.card + (T.card : ℝ) := by
      exact_mod_cast card_inter_add_card_union U T
    have hv : (S.card : ℝ) ≤ V.card := by exact_mod_cast card_le_card hs
    rw [hi]
    unfold U T at hu he ⊢
    linarith only [partition V x, partition V y, hd x hx, hd y hy, hv, hu, he]

/-- A common neighborhood with a dense core of good pairs. The common
partners may lie anywhere in that neighborhood. -/
theorem dense_core (A : Finset X) (B : Finset Y) (U : Y → Finset X)
    (hU : ∀ b ∈ B, U b ⊆ A)
    (hN : 0 < N) (hW : 0 < W) (hA : A.card ≤ N) (hB : B.card ≤ N)
    (hd : (N : ℝ)^2/W ≤ ∑ b ∈ B, ((U b).card : ℝ)) :
    ∃ b ∈ B, ∃ S ⊆ U b, (N : ℝ)/(4*W) ≤ S.card ∧
      (∀ x ∈ S, (S.card : ℝ)/2 ≤ (S.filter (Good B U N W x)).card) ∧
      (∀ x ∈ S, ∀ y ∈ S, (S.card : ℝ)/2 ≤
        ((U b).filter fun z ↦ Good B U N W x z ∧ Good B U N W y z).card) := by
  obtain ⟨b, hb, hv, hbad⟩ := neighborhood A B U hU hN hW hA hB hd
  have hpos : 0 < ((U b).card : ℝ) := lt_of_lt_of_le (by positivity) hv
  obtain ⟨S, hs, hsize, hgood⟩ := prune (U b) (Good B U N W) hpos hbad
  refine ⟨b, hb, S, hs, ?_, partners (U b) S (Good B U N W) hs hsize hgood⟩
  rw [mul_comm (4 : ℝ), ← div_div]
  linarith only [hv, hsize, hpos]

end
end ExplicitRIP.Slope.Popular
