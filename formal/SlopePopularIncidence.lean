import SlopePopularBase

/-! # Double counting neighborhoods and intersections -/

open Finset

namespace ExplicitRIP.Slope.Popular
noncomputable section

variable {X Y : Type} [DecidableEq X]

/-- Common right neighbors of two left vertices. -/
def common (B : Finset Y) (U : Y → Finset X) (x y : X) : Finset Y :=
  B.filter fun b ↦ x ∈ U b ∧ y ∈ U b

/-- Count triples (b,x,y) with x and y in the neighborhood U(b), subject
to an arbitrary extra restriction on the ordered pair (x,y). -/
lemma count_pairs (A : Finset X) (B : Finset Y) (U : Y → Finset X)
    (hU : ∀ b ∈ B, U b ⊆ A) (P : X → X → Prop) [DecidableRel P] :
    (∑ b ∈ B, ∑ x ∈ U b, (((U b).filter (P x)).card : ℝ)) =
      ∑ x ∈ A, ∑ y ∈ A, if P x y then ((common B U x y).card : ℝ) else 0 := by
  calc
    _ = ∑ b ∈ B, ∑ x ∈ A, ∑ y ∈ A,
        if x ∈ U b ∧ y ∈ U b ∧ P x y then (1 : ℝ) else 0 := by
      refine sum_congr rfl fun b hb ↦ ?_
      nth_rw 1 [← inter_eq_right.mpr (hU b hb)]
      rw [← sum_ite_mem]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ U b
      · simp only [hx, ite_true, true_and, sum_boole]
        rw [← filter_filter, filter_mem_eq_inter, inter_eq_right.mpr (hU b hb)]
      · simp [hx]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases h : P x y <;> simp [h, common, sum_boole]

lemma count_all_pairs (A : Finset X) (B : Finset Y) (U : Y → Finset X)
    (hU : ∀ b ∈ B, U b ⊆ A) :
    (∑ b ∈ B, ((U b).card : ℝ)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ((common B U x y).card : ℝ) := by
  simpa [sq] using count_pairs A B U hU (fun _ _ ↦ True)

omit [DecidableEq X] in
lemma card_cauchy (B : Finset Y) (U : Y → Finset X) :
    (∑ b ∈ B, ((U b).card : ℝ))^2 ≤
      (B.card : ℝ) * ∑ b ∈ B, ((U b).card : ℝ)^2 := by
  simpa using ExplicitRIP.Walsh.power_sum_le B (fun b ↦ ((U b).card : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) 1

variable [DecidableEq Y]

/-- Cauchy–Schwarz on point multiplicities, expressed using pairwise
intersections of the original sets. -/
lemma intersection_moment (A : Finset X) (B : Finset Y) (T : X → Finset Y)
    (hT : ∀ x ∈ A, T x ⊆ B) :
    (∑ x ∈ A, ((T x).card : ℝ))^2 ≤
      (B.card : ℝ) * ∑ x ∈ A, ∑ y ∈ A, ((T x ∩ T y).card : ℝ) := by
  let U := fun b ↦ A.filter fun x ↦ b ∈ T x
  have hU (b) (_ : b ∈ B) : U b ⊆ A := filter_subset _ _
  have hsum : (∑ b ∈ B, ((U b).card : ℝ)) = ∑ x ∈ A, ((T x).card : ℝ) := by
    unfold U
    simp only [← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hT x hx)]
  have h := card_cauchy B U
  rw [hsum, count_all_pairs A B U hU] at h
  apply h.trans_eq
  congr 1
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  have he : common B U x y = T x ∩ T y := by
    ext b
    simp only [common, mem_filter, U, hx, hy, true_and, mem_inter]
    exact and_iff_right_of_imp fun h ↦ hT x hx h.1
  rw [he]

end
end ExplicitRIP.Slope.Popular
