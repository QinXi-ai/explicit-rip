import CrossGeometryFourier
import CrossGeometryLabels

/-! # Common Fourier coordinates for a class -/

open Finset
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] {m : ℕ} {t : K}
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The first argument y is the class's own fixed vector. The second argument X
is the opposite frequency. Each change of label uses only the class's own B. -/
def common (t : K) (B : V K m → Mtx K m) (u : Point K m → E)
    (y X p₀ : V K m) : E :=
  lineFourier t y (fun w ↦ u (linePoint t y (shift t (B y) (X+y) p₀) w)) X

lemma common_map (t : K) (B : V K m → Mtx K m) (A : E →ₗ[ℂ] F)
    (u : Point K m → E) (y X p₀ : V K m) :
    common t B (fun x ↦ A (u x)) y X p₀ = A (common t B u y X p₀) := by
  simp only [common, lineFourier, map_smul, map_sum]

/-- The exact contribution of the two independent Fourier sums to a line pair. -/
lemma line_pair (t : K) (X y : V K m) (u v : V K m → E) :
    (∑ z, ∑ w, χ (t⁻¹ * ((z+w) ⬝ᵥ (X+y))) / Fintype.card (V K m) *
        inner ℂ (u z) (v w)) =
      inner ℂ (lineFourier t X u y) (lineFourier t y v X) := by
  simp only [lineFourier, inner_smul_left, inner_smul_right, conj_normFactor,
    sum_inner, conj_χ, mul_sum]
  simp only [inner_sum, inner_smul_right, mul_sum]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun w _ ↦ ?_
  rw [add_dotProduct, mul_add, χ_add, add_comm y X, div_eq_mul_inv, ← normFactor_sq]
  ring

omit [Algebra (ZMod 2) K] in
lemma sum_lines {A : Type*} [AddCommMonoid A] (t : K) (f : Point K m → A) :
    ∑ x, f x = ∑ X, ∑ p, ∑ z, f (linePoint t X p z) := by
  rw [← (lineEquiv m t).sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun X _ ↦ Fintype.sum_prod_type _

variable [DecidableEq K]

theorem common_inner (ht : t ≠ 0) (B : V K m → Mtx K m) (u v : Point K m → E) :
    (∑ y, ∑ X, ∑ p₀, inner ℂ (common t B u y X p₀) (common t B v y X p₀)) =
      ∑ x, inner ℂ (u x) (v x) := by
  rw [sum_lines t (fun x ↦ inner ℂ (u x) (v x))]
  refine sum_congr rfl fun y _ ↦ ?_
  calc
    _ = ∑ X, ∑ r, inner ℂ (lineFourier t y (fun w ↦ u (linePoint t y r w)) X)
        (lineFourier t y (fun w ↦ v (linePoint t y r w)) X) := by
      refine sum_congr rfl fun X _ ↦ ?_
      exact (shiftEquiv t (B y) (X+y)).sum_comp (fun r ↦
        inner ℂ (lineFourier t y (fun w ↦ u (linePoint t y r w)) X)
          (lineFourier t y (fun w ↦ v (linePoint t y r w)) X))
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ ↦ lineFourier_inner ht y _ _

theorem common_parseval (ht : t ≠ 0) (B : V K m → Mtx K m) (u : Point K m → E) :
    (∑ y, ∑ X, ∑ p₀, ‖common t B u y X p₀‖^2) = ∑ x, ‖u x‖^2 := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum,
    Complex.ofReal_pow] using common_inner ht B u u

/-- Recover the physical value at a point, with the inverse shift performed
separately for each frequency before applying the transpose transform. -/
theorem common_inverse (ht : t ≠ 0) (B : V K m → Mtx K m) (u : Point K m → E)
    (y r w : V K m) :
    lineInverse t y (fun X ↦ common t B u y X (shift t (B y) (X+y) r)) w =
      u (linePoint t y r w) := by
  simp only [common, shift_twice, lineInverse_lineFourier ht]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.line_pair
#print axioms ExplicitRIP.Geometry.common_parseval
#print axioms ExplicitRIP.Geometry.common_inverse
