import CrossGeometryMixed
import LocalTheorem

/-! # Small matched blocks are modulated Walsh rectangles -/

open Finset
open scoped Matrix

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {m : ℕ} {a g t : K}
variable {ι : Type} {A C : Finset (Free K m × ι)}

/-- A separate diagonal phase on the selected rows or columns. -/
def rotate (t : K) (v : EuclideanSpace ℂ A) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun p : A ↦ sidePhase t p.val.1 * v p)

lemma rotate_apply (t : K) (v : EuclideanSpace ℂ A) (p : A) :
    rotate t v p = sidePhase t p.val.1 * v p := rfl

@[simp] lemma rotate_norm (t : K) (v : EuclideanSpace ℂ A) : ‖rotate t v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, rotate_apply, norm_mul, norm_sidePhase, one_mul]

@[simp] lemma rotate_twice (t : K) (v : EuclideanSpace ℂ A) : rotate t (rotate t v) = v := by
  ext p
  rw [rotate_apply, rotate_apply, ← mul_assoc]
  unfold sidePhase χ
  split <;> simp

variable [Fintype K] [Fintype ι]

omit [Algebra (ZMod 2) K] in
lemma sqrt_card_free (K : Type) [Field K] [Fintype K] (m : ℕ) :
    ((Real.sqrt (Fintype.card (Free K m) : ℝ) : ℝ) : ℂ) = Fintype.card (V K m) := by
  rw [Fintype.card_prod, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

variable [DecidableEq K] [DecidableEq ι]

/-- The actual middle-factor cross entries multiplied by the inner products
of the modulation columns in an arbitrary rectangular restriction. -/
def matchedBlock (a g t : K) (B D : V K m → Mtx K m) (M : Mtx K m) (l : V K m)
    (u : Free K m → ι → EuclideanSpace ℂ ι) (A C : Finset (Free K m × ι)) :
    EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ C :=
  (Matrix.toEuclideanLin (Matrix.of fun (r : C) (p : A) ↦
    cross a g B D (leftPoint t M l p.val.1) (rightPoint t M l r.val.1) *
      inner ℂ (u p.val.1 p.val.2) (u r.val.1 r.val.2))).toContinuousLinearMap

variable [CharP K 2]
variable {B D : V K m → Mtx K m} {M : Mtx K m}

theorem matchedBlock_apply (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm)
    (hM : ∀ p : A, ∀ r : C, B p.val.1.1 + D r.val.1.1 = M)
    (l : V K m) (u : Free K m → ι → EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ A) :
    matchedBlock a g t B D M l u A C v =
      rotate t (Walsh.modulatedRestricted (mixed m t) u A C (rotate t v)) := by
  ext r
  rw [rotate_apply, Walsh.modulatedRestricted, smul_apply, sqrt_card_free]
  change (∑ p : A, (cross a g B D (leftPoint t M l p.val.1) (rightPoint t M l r.val.1) *
      inner ℂ (u p.val.1 p.val.2) (u r.val.1 r.val.2)) * v p) =
    sidePhase t r.val.1 * ((Fintype.card (V K m) : ℂ)⁻¹ *
      ∑ p : A, (Walsh.χ (mixed m t) p.val.1 r.val.1 *
        inner ℂ (u p.val.1 p.val.2) (u r.val.1 r.val.2)) * rotate t v p)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [cross_labels hag ht hB hD M l l _ _ (hM p r), ite_eq_left rfl, rotate_apply]
  ring

theorem matchedBlock_norm (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm)
    (hM : ∀ p : A, ∀ r : C, B p.val.1.1 + D r.val.1.1 = M)
    (l : V K m) (u : Free K m → ι → EuclideanSpace ℂ ι) :
    ‖matchedBlock a g t B D M l u A C‖ = ‖Walsh.modulatedRestricted (mixed m t) u A C‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro v hv
    rw [matchedBlock_apply hag ht hB hD hM, rotate_norm]
    simpa only [rotate_norm, hv, mul_one] using
      (Walsh.modulatedRestricted (mixed m t) u A C).le_opNorm (rotate t v)
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro v hv
    simpa only [matchedBlock_apply hag ht hB hD hM, rotate_norm, rotate_twice, hv, mul_one]
      using (matchedBlock a g t B D M l u A C).le_opNorm (rotate t v)

/-- The local modulation theorem applies to the actual matched matrix under
any separate row and column restrictions satisfying the two size bounds. -/
theorem matchedBlock_small (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm)
    (hM : ∀ p : A, ∀ r : C, B p.val.1.1 + D r.val.1.1 = M)
    (l : V K m) {u : Free K m → ι → EuclideanSpace ℂ ι} {T : ℝ} (hu : Walsh.LocalBounds T u)
    (hA : (A.card : ℝ) ≤ T^3200 * T^((80:ℝ)/100))
    (hC : (C.card : ℝ) ≤ T^3200 * T^((80:ℝ)/100)) :
    ‖matchedBlock a g t B D M l u A C‖ ≤ T^(-(8:ℝ)/1000) := by
  rw [matchedBlock_norm hag ht hB hD hM]
  exact hu.block _ (mixed_separating m ht) A C hA hC

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.matchedBlock_norm
#print axioms ExplicitRIP.Geometry.matchedBlock_small
