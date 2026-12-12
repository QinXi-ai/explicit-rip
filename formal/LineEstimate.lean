import DualMoments

/-!
# Uniform control of arbitrary selections on an affine line

The same high moment used in the block argument bounds the *weighted*
tail without taking a union over modulation labels.
-/

open Finset Real
open scoped Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

lemma weighted_tail {a z b : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hb : 0 < b) (s : ℕ) :
    a * z^s ≤ z^(s+1) / b + a^(s+1) * b^s := by
  rcases le_total (a*b) z with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply (le_div_iff₀ hb).mpr
    rw [pow_succ, mul_comm a, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hz _)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [pow_succ', mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz h _) ha

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
variable [Fintype G] [DecidableEq G]
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The line may be any affine slice on which the moment bound applies.
The index set I x may vary freely with the point. -/
theorem line_estimate (u : G → ι → V)
    {s : ℕ} {M R b : ℝ} (hb : 0 < b)
    (hm : Moment u (2*(s+1)) M R)
    (H : Submodule (ZMod 2) G) (v : G) (hsize : M ≤ (pts H).card)
    (I : G → Finset ι) (z : V) :
    (∑ x ∈ pts H + {v}, ∑ i ∈ I x, ‖inner ℂ (u x i) z‖^2) ≤
      ((∑ x ∈ pts H + {v}, ((I x).card : ℝ)) / b +
       (pts H).card * (R * b^s)) * ‖z‖^2 := by
  let A := pts H + {v}
  let a (x : G) (i : ι) := ‖inner ℂ (u x i) z‖^2
  let w := ‖z‖^2
  have hw : 0 ≤ w := sq_nonneg _
  have ha (x : G) (i : ι) : 0 ≤ a x i := sq_nonneg _
  by_cases hz : z = 0
  · simp [hz]
  have ht : (∑ x ∈ A, ∑ i, (a x i)^(s+1)) ≤
      R * (pts H).card * w^(s+1) := by
    simpa only [a, w, ← pow_mul] using hm H v hsize z
  have hx (x : G) :
      (∑ i ∈ I x, a x i) * w^s ≤
      ((I x).card : ℝ) * (w^(s+1) / b) + (∑ i, (a x i)^(s+1)) * b^s := by
    rw [sum_mul, ← nsmul_eq_mul, ← sum_const, sum_mul]
    calc
      _ ≤ ∑ i ∈ I x, (w^(s+1)/b + (a x i)^(s+1)*b^s) :=
        sum_le_sum fun i _ ↦ weighted_tail (ha x i) hw hb s
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add_right (sum_le_univ_sum_of_nonneg
          (fun i ↦ mul_nonneg (pow_nonneg (ha x i) _) (pow_pos hb _).le)) _
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < w from sq_pos_of_pos
    (norm_pos_iff.mpr hz)) s)
  calc
    _ ≤ ∑ x ∈ A, (((I x).card : ℝ) * (w^(s+1)/b) + (∑ i, (a x i)^(s+1))*b^s) := by
      rw [sum_mul]
      exact sum_le_sum fun x _ ↦ hx x
    _ ≤ (∑ x ∈ A, ((I x).card : ℝ)) * (w^(s+1)/b) +
        R*(pts H).card*w^(s+1)*b^s := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right ht (pow_pos hb _).le) _
    _ = _ := by
      change _ = ((∑ x ∈ A, ((I x).card : ℝ)) / b + (pts H).card * (R*b^s)) * w * w^s
      rw [pow_succ]
      ring

/-- An auxiliary tensor factor is handled by summing in an orthonormal
coordinate system indexed by κ. -/
theorem line_tensor {κ : Type*} [Fintype κ] (u : G → ι → V)
    {s : ℕ} {M R b e : ℝ} (hb : 0 < b)
    (hm : Moment u (2*(s+1)) M R) (he : R * b^s ≤ e)
    (H : Submodule (ZMod 2) G) (v : G) (hsize : M ≤ (pts H).card)
    (I : G → Finset ι) (z : κ → V) :
    (∑ k, ∑ x ∈ pts H + {v}, ∑ i ∈ I x, ‖inner ℂ (u x i) (z k)‖^2) /
      ((pts H).card : ℝ) ≤
       ((∑ x ∈ pts H + {v}, ((I x).card : ℝ)) / (((pts H).card : ℝ) * b) + e) *
       (∑ k, ‖z k‖^2) := by
  have hn := pts_pos H
  apply (div_le_iff₀ hn).mpr
  have hsum := sum_le_sum (s := (univ : Finset κ))
    (fun k _ ↦ line_estimate u hb hm H v hsize I (z k))
  rw [← mul_sum] at hsum
  apply hsum.trans
  rw [mul_right_comm _ (∑ k, ‖z k‖^2)]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [add_mul, mul_comm e]
  apply add_le_add _ (mul_le_mul_of_nonneg_left he hn.le)
  exact le_of_eq (by field_simp)

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.line_estimate
#print axioms ExplicitRIP.Walsh.line_tensor
