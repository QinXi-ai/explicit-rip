import FrameScalarSum

/-! # Square-root cancellation for the cubic signs of the scalar frame -/

open Finset Real

namespace ExplicitRIP.Frame
noncomputable section

variable {K : Type} [Field K] [Fintype K]

private lemma square_displacements (f : K → ℝ) :
    (∑ x, f x)^2 = ∑ z, ∑ x, f x * f (x+z) := by
  rw [sq, sum_mul_sum, sum_comm (f := fun z x ↦ f x * f (x+z))]
  exact sum_congr rfl fun x _ ↦
    (Equiv.sum_comp (Equiv.addLeft x) (fun y ↦ f x * f y)).symm

variable [Algebra (ZMod 2) K] [CharP K 2]

/-- Squaring the cubic sum leaves at most four nonzero correlations, each of
magnitude at most the field cardinality. This applies in both even and odd degree. -/
theorem cubic_sum_bound {t : K} (ht : t ≠ 0) (w : K) :
    |∑ x, traceSign (t*x^3+w*x)| ≤ 2 * √(Fintype.card K:ℝ) := by
  classical
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, square_displacements, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  simp only [displacement_sign, ← mul_sum]
  calc
    _ ≤ ∑ z, if displacement t z = 0 then (Fintype.card K:ℝ) else 0 := by
      refine sum_le_sum fun z _ ↦ ?_
      by_cases hz : displacement t z = 0
      · simp only [hz, zero_mul, traceSign_zero, sum_const, card_univ, nsmul_eq_mul,
          mul_one, ↓reduceIte]
        exact mul_le_of_le_one_left (Nat.cast_nonneg _)
          ((le_abs_self _).trans_eq (traceSign_abs _))
      · rw [ite_eq_right hz, traceSign_sum_sq_zero hz, mul_zero]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num; exact four_displacements ht)
        (Nat.cast_nonneg _)

/-- The normalized cubic column with batch parameter t and linear parameter w. -/
def scalar (t w x : K) : ℝ := (√(Fintype.card K:ℝ))⁻¹ * traceSign (t*x^3+w*x)

omit [CharP K 2] in
lemma scalar_flat (t w x : K) :
    scalar t w x = (√(Fintype.card K:ℝ))⁻¹ ∨ scalar t w x = -(√(Fintype.card K:ℝ))⁻¹ := by
  unfold scalar traceSign
  split <;> simp

omit [CharP K 2] in
lemma scalar_inner (t s u v : K) :
    (∑ x, scalar t u x * scalar s v x) =
      (∑ x, traceSign ((t+s)*x^3+(u+v)*x)) / (Fintype.card K:ℝ) := by
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [scalar, scalar, mul_mul_mul_comm, ← sq, inv_pow, sq_sqrt (Nat.cast_nonneg _),
    ← traceSign_add, add_mul, add_mul, add_add_add_comm (t*x^3) (u*x), mul_comm]

lemma scalar_unit (t w : K) : ∑ x, scalar t w x * scalar t w x = 1 := by
  rw [scalar_inner]
  simp only [CharTwo.add_self_eq_zero, zero_mul, traceSign_zero, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

lemma scalar_orthogonal (t : K) {u v : K} (huv : u ≠ v) :
    ∑ x, scalar t u x * scalar t v x = 0 := by
  rw [scalar_inner]
  simp only [CharTwo.add_self_eq_zero t, zero_mul, zero_add,
    traceSign_sum_zero (mt CharTwo.add_eq_zero.mp huv), zero_div]

lemma scalar_cross {t s : K} (hts : t ≠ s) (u v : K) :
    |∑ x, scalar t u x * scalar s v x| ≤ 2 / √(Fintype.card K:ℝ) := by
  have hn : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [scalar_inner, abs_div, abs_of_pos hn, div_le_div_iff₀ hn (sqrt_pos.mpr hn)]
  exact (mul_le_mul_of_nonneg_right (cubic_sum_bound (mt CharTwo.add_eq_zero.mp hts) (u+v))
    (sqrt_nonneg _)).trans_eq (by rw [mul_assoc, mul_self_sqrt hn.le])

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.cubic_sum_bound
#print axioms ExplicitRIP.Frame.scalar_orthogonal
#print axioms ExplicitRIP.Frame.scalar_cross
