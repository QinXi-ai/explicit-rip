import CrossGeometryBase

/-! # Flat orthogonal bases with coordinate-dependent quadratic phases -/

open Finset
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] {m : ℕ}

/-- The coefficient of v₂ can be summed independently of the remaining
quadratic and linear terms. -/
def phase (a : K) (B : V K m → Mtx K m) (v x : Point K m) : K :=
  a^2 * (v.1 ⬝ᵥ v.2.1) + (v.1 ⬝ᵥ (B x.2.1 *ᵥ v.2.2)) + a * (v.2.1 ⬝ᵥ v.2.2)
    + (x.1 ⬝ᵥ v.1) + (x.2.1 ⬝ᵥ v.2.1) + (x.2.2 ⬝ᵥ v.2.2)

def remaining (B : Mtx K m) (p z u w : V K m) : K :=
  (u ⬝ᵥ (B *ᵥ w)) + (p ⬝ᵥ u) + (z ⬝ᵥ w)

lemma phase_pair [CharP K 2] (a g : K) (B D : V K m → Mtx K m)
    (x y : Point K m) (u v w : V K m) :
    phase a B (u,v,w) x + phase g D (u,v,w) y =
      (((a+g)^2 • u + (a+g) • w + (x.2.1+y.2.1)) ⬝ᵥ v) +
        remaining (B x.2.1+D y.2.1) (x.1+y.1) (x.2.2+y.2.2) u w := by
  simp only [phase, remaining, CharTwo.add_sq, Matrix.add_mulVec, dotProduct_add,
    add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm w v]
  ring

variable [Algebra (ZMod 2) K] [Fintype K]

/-- The middle factor of a base column, with the row argument first. -/
def middle (a : K) (B : V K m → Mtx K m) (v x : Point K m) : ℂ :=
  normFactor K m ^ 3 * χ (phase a B v x)

/-- Exact column inner product, with arbitrary matrix-valued color maps. -/
def cross (a g : K) (B D : V K m → Mtx K m) (x y : Point K m) : ℂ :=
  ∑ v, conj (middle a B v x) * middle g D v y

theorem middle_flat (a : K) (B : V K m → Mtx K m) (v x : Point K m) :
    middle a B v x = normFactor K m ^ 3 ∨ middle a B v x = -(normFactor K m ^ 3) := by
  unfold middle χ
  split <;> simp

theorem middle_norm (a : K) (B : V K m → Mtx K m) (v x : Point K m) :
    ‖middle a B v x‖ = (Real.sqrt (Fintype.card (V K m) : ℝ))⁻¹ ^ 3 := by
  rw [middle, norm_mul, norm_χ, mul_one, norm_pow, normFactor, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private lemma middle_product (a g : K) (B D : V K m → Mtx K m) (v x y : Point K m) :
    conj (middle a B v x) * middle g D v y =
      (Fintype.card (V K m) : ℂ)⁻¹ ^ 3 * χ (phase a B v x + phase g D v y) := by
  rw [middle, middle, map_mul, map_pow, conj_normFactor, conj_χ, χ_add,
    ← normFactor_sq]
  ring

variable [DecidableEq K] [CharP K 2]

/-- Summing out v₂ imposes one exact vector constraint. -/
theorem cross_reduce (a g : K) (B D : V K m → Mtx K m) (x y : Point K m) :
    cross a g B D x y = (Fintype.card (V K m) : ℂ)⁻¹ ^ 2 *
      ∑ u : V K m, ∑ w : V K m,
        if (a+g)^2 • u + (a+g) • w + (x.2.1+y.2.1) = 0 then
          χ (remaining (B x.2.1+D y.2.1) (x.1+y.1) (x.2.2+y.2.2) u w)
        else 0 := by
  have hq : (Fintype.card (V K m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cross, middle_product, ← mul_sum]
  rw [Fintype.sum_prod_type, show (Fintype.card (V K m) : ℂ)⁻¹ ^ 2 =
    (Fintype.card (V K m) : ℂ)⁻¹ ^ 3 * Fintype.card (V K m) by field_simp, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_prod_type, sum_comm, mul_sum]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [phase_pair, χ_add, ← sum_mul, sum_χ_dot, ite_mul, zero_mul, mul_ite, mul_zero]

omit [CharP K 2] in
private lemma remaining_zero (p z : V K m) :
    ∑ u, ∑ w, χ (remaining 0 p z u w) =
      (if p = 0 then (Fintype.card (V K m) : ℂ) else 0) *
      (if z = 0 then (Fintype.card (V K m) : ℂ) else 0) := by
  simp only [remaining, Matrix.zero_mulVec, dotProduct_zero, zero_add, χ_add, ← mul_sum,
    ← sum_mul, sum_χ_dot]

/-- Orthogonality does not require the matrices to be symmetric. Distinct
middle coordinates vanish before the matrices are compared. -/
theorem middle_orthogonal (a : K) (B : V K m → Mtx K m) (x y : Point K m) :
    cross a a B B x y = if x = y then 1 else 0 := by
  have hq : (Fintype.card (V K m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he (p q : V K m) : p + q = 0 ↔ p = q := by
    rw [← ZModModule.sub_eq_add, sub_eq_zero]
  rw [cross_reduce]
  by_cases h : x.2.1 = y.2.1
  · simp only [CharTwo.add_self_eq_zero, zero_pow (by decide : 2 ≠ 0), zero_smul,
      he, h, ↓reduceIte, ZModModule.add_self, remaining_zero]
    by_cases hp : x.1 = y.1 <;> by_cases hz : x.2.2 = y.2.2 <;>
      simp [hp, h, hz, Prod.ext_iff]
    field_simp
  · simp [CharTwo.add_self_eq_zero, he, h, Prod.ext_iff]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.middle_flat
#print axioms ExplicitRIP.Geometry.cross_reduce
#print axioms ExplicitRIP.Geometry.middle_orthogonal
