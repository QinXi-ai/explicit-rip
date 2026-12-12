import CrossGeometryBase

/-! # Inversion and Plancherel for the shifted line transform -/

open Finset
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}

lemma line_orthogonality (ht : t ≠ 0) (y w z : V K m) :
    ∑ X, χ (t⁻¹ * (w ⬝ᵥ (X+y))) * χ (t⁻¹ * (z ⬝ᵥ (X+y))) =
      if w = z then (Fintype.card (V K m) : ℂ) else 0 := by
  simp only [← χ_add, ← mul_add, ← add_dotProduct]
  have h := Equiv.sum_comp (Equiv.addRight y) (fun X ↦ χ ((t⁻¹ • (w+z)) ⬝ᵥ X))
  rw [sum_χ_dot] at h
  have hw : w+z = 0 ↔ w=z := by rw [← ZModModule.sub_eq_add, sub_eq_zero]
  simpa only [Equiv.coe_addRight, smul_dotProduct, smul_eq_mul, smul_eq_zero, inv_eq_zero,
    or_iff_right ht, hw] using h

lemma frequency_orthogonality (ht : t ≠ 0) (y X Y : V K m) :
    ∑ w, χ (t⁻¹ * (w ⬝ᵥ (X+y))) * χ (t⁻¹ * (w ⬝ᵥ (Y+y))) =
      if X = Y then (Fintype.card (V K m) : ℂ) else 0 := by
  simp only [← χ_add, ← mul_add, ← dotProduct_add, add_add_add_comm X y Y y,
    ZModModule.add_self, add_zero]
  have h := sum_χ_dot (t⁻¹ • (X+Y))
  have hX : X+Y = 0 ↔ X=Y := by rw [← ZModModule.sub_eq_add, sub_eq_zero]
  simpa only [smul_dotProduct, smul_eq_mul, smul_eq_zero, inv_eq_zero, or_iff_right ht,
    hX, dotProduct_comm (X+Y)] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [Algebra (ZMod 2) K] in
private lemma double_transform (A : V K m → V K m → ℂ)
    (hA : ∀ w z, ∑ X, A w X * A z X =
      if w = z then (Fintype.card (V K m) : ℂ) else 0)
    (f : V K m → E) (w : V K m) :
    normFactor K m • (∑ X, A w X • (normFactor K m • ∑ z, A z X • f z)) = f w := by
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul]
  have hh (z X : V K m) : normFactor K m * (A w X * (normFactor K m * A z X)) =
      (normFactor K m * normFactor K m) * (A w X * A z X) := by ring
  simp only [hh, ← mul_sum, hA, mul_ite, mul_zero, normFactor_cancel, ite_smul,
    zero_smul, one_smul]
  simp

theorem lineInverse_lineFourier (ht : t ≠ 0) (y : V K m) (f : V K m → E) :
    lineInverse t y (lineFourier t y f) = f := by
  funext w
  exact double_transform (fun w X ↦ χ (t⁻¹ * (w ⬝ᵥ (X+y))))
    (line_orthogonality ht y) f w

theorem lineFourier_lineInverse (ht : t ≠ 0) (y : V K m) (f : V K m → E) :
    lineFourier t y (lineInverse t y f) = f := by
  funext X
  exact double_transform (fun X w ↦ χ (t⁻¹ * (w ⬝ᵥ (X+y))))
    (frequency_orthogonality ht y) f X

omit [DecidableEq K] in
theorem lineFourier_adjoint (t : K) (y : V K m) (f g : V K m → E) :
    ∑ X, inner ℂ (lineFourier t y f X) (g X) =
      ∑ w, inner ℂ (f w) (lineInverse t y g w) := by
  simp only [lineFourier, lineInverse, inner_smul_left, inner_smul_right, conj_normFactor,
    sum_inner, inner_sum, conj_χ, mul_sum]
  rw [sum_comm]

theorem lineFourier_inner (ht : t ≠ 0) (y : V K m) (f g : V K m → E) :
    ∑ X, inner ℂ (lineFourier t y f X) (lineFourier t y g X) =
      ∑ w, inner ℂ (f w) (g w) := by
  rw [lineFourier_adjoint, lineInverse_lineFourier ht]

theorem lineFourier_parseval (ht : t ≠ 0) (y : V K m) (f : V K m → E) :
    ∑ X, ‖lineFourier t y f X‖^2 = ∑ w, ‖f w‖^2 := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum,
    Complex.ofReal_pow]
    using lineFourier_inner ht y f f

theorem lineInverse_parseval (ht : t ≠ 0) (y : V K m) (f : V K m → E) :
    ∑ w, ‖lineInverse t y f w‖^2 = ∑ X, ‖f X‖^2 := by
  rw [← lineFourier_parseval ht y (lineInverse t y f), lineFourier_lineInverse ht]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.lineInverse_lineFourier
#print axioms ExplicitRIP.Geometry.lineFourier_lineInverse
#print axioms ExplicitRIP.Geometry.lineFourier_parseval
