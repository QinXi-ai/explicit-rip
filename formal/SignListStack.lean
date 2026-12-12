import SignListUnion

/-!
# A stack of flat orthogonal transforms with diagonal signs

The coefficient matrix of each signed-support test has two bounds.
Every row has small squared norm by flatness, and the transpose is
a contraction by orthogonality, even after dropping output entries.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {I X : Type} [Fintype X] [DecidableEq X]

/-- Real flat orthogonal matrix, in the orientation of its columns. -/
structure FlatOrthogonal (W : X → X → ℝ) : Prop where
  flat : ∀ x y, (Fintype.card X : ℝ) * (W x y)^2 = 1
  orth : ∀ y z, (∑ x, W x y * W x z) = if y = z then 1 else 0

variable {W : X → X → ℝ}

theorem FlatOrthogonal.isometry (hW : FlatOrthogonal W) (b : X → ℝ) :
    (∑ x, (∑ y, W x y * b y)^2) = ∑ y, b y ^ 2 := by
  calc
    _ = ∑ x, ∑ y, ∑ z, W x y * W x z * (b y * b z) := by
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sq, sum_mul]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ ↦ by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sum_comm]
      simp only [← sum_mul, hW.orth]
      simp [ite_mul, sq]

/-- The y-th column of the i-th signed matrix, evaluated at x. -/
def entry (W : X → X → ℝ) (σ : I × X → Bool) (x : X) (q : I × X) :=
  sign (σ (q.1,x)) * W x q.2

variable [Fintype I] [DecidableEq I]

/-- A coordinate of the signed transform as a linear form on all signs. -/
def row (W : X → X → ℝ) (f : X → ℝ) (q a : I × X) :=
  if a.1 = q.1 then f a.2 * W a.2 q.2 else 0

omit [DecidableEq X] in
lemma score_row (W : X → X → ℝ) (f : X → ℝ) (q : I × X) (σ : I × X → Bool) :
    score (row W f q) σ = ∑ x, f x * entry W σ x q := by
  rw [score, Fintype.sum_prod_type, sum_eq_single q.1]
  · refine sum_congr rfl fun x _ ↦ ?_
    simp only [row, entry, ↓reduceIte]
    exact mul_left_comm _ _ _
  · intro i _ hi
    simp [row,hi]
  · simp

lemma FlatOrthogonal.row_energy (hW : FlatOrthogonal W) (f : X → ℝ) (q : I × X) :
    (Fintype.card X : ℝ) * (∑ a, (row W f q a)^2) = ∑ x, f x ^ 2 := by
  rw [Fintype.sum_prod_type, sum_eq_single q.1]
  · rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [row, ↓reduceIte, mul_pow, mul_left_comm (Fintype.card X : ℝ) ((f x)^2),
      hW.flat, mul_one]
  · intro i _ hi
    simp [row,hi]
  · simp

omit [DecidableEq X] in
private lemma row_pair (W : X → X → ℝ) (f : X → ℝ) (b : I × X → ℝ) (i : I) (x : X) :
    (∑ q, row W f q (i,x) * b q) = f x * ∑ y, W x y * b (i,y) := by
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp [row, mul_sum, mul_assoc]
  · intro j _ hj
    simp [row, Ne.symm hj]
  · simp

theorem FlatOrthogonal.dual (hW : FlatOrthogonal W) {f : X → ℝ} (hf : ∀ x, f x ^ 2 ≤ 1) :
    DualBound (row (I := I) W f) := by
  intro D b
  let b' (q : I × X) := if q ∈ D then b q else 0
  have he (a : I × X) : (∑ q ∈ D, row W f q a * b q) = ∑ q, row W f q a * b' q := by
    simp only [b', mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hb : (∑ q ∈ D, b q^2) = ∑ q, b' q^2 := by
    simp only [b', ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), ← sum_filter,
      filter_mem_eq_inter, univ_inter]
  simp only [he, hb]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_le_sum fun i _ ↦ ?_
  refine le_trans ?_ (le_of_eq (hW.isometry (fun y ↦ b' (i,y))))
  refine sum_le_sum fun x _ ↦ ?_
  rw [row_pair, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (hf x)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.isometry
#print axioms ExplicitRIP.SignList.FlatOrthogonal.dual

