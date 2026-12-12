import SignListOrthogonal

/-! # Synthesis by a real matrix on complex Euclidean spaces -/

open Finset
open scoped Matrix ComplexConjugate InnerProductSpace

namespace ExplicitRIP.SignList
noncomputable section

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def synth (M : X → Y → ℝ) : EuclideanSpace ℂ Y →ₗ[ℂ] EuclideanSpace ℂ X :=
  Matrix.toEuclideanLin (Matrix.of fun x y ↦ (M x y : ℂ))

omit [Fintype X] [DecidableEq X] in
lemma synth_apply (M : X → Y → ℝ) (v : EuclideanSpace ℂ Y) (x : X) :
    synth M v x = ∑ y, (M x y : ℂ) * v y := rfl

lemma adjoint_apply (M : X → Y → ℝ) (w : EuclideanSpace ℂ X) (y : Y) :
    LinearMap.adjoint (synth M) w y = ∑ x, w x * (M x y : ℂ) := by
  rw [synth, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change (∑ x, conj (M x y : ℂ) * w x) = _
  exact sum_congr rfl fun _ _ ↦ by rw [Complex.conj_ofReal,mul_comm]

/-- Orthogonal columns give an exact complex isometry. -/
theorem synth_left_inverse {M : X → Y → ℝ}
    (h : ∀ r t, (∑ x, M x r * M x t) = if r = t then 1 else 0)
    (v : EuclideanSpace ℂ Y) : LinearMap.adjoint (synth M) (synth M v) = v := by
  apply PiLp.ext
  intro t
  rw [adjoint_apply]
  simp only [synth_apply, sum_mul]
  rw [sum_comm]
  have he (r : Y) :
      ∑ x, (M x r : ℂ) * v r * (M x t : ℂ) = (↑(∑ x, M x r * M x t) : ℂ) * v r := by
    rw [Complex.ofReal_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by rw [Complex.ofReal_mul, mul_right_comm]
  simp only [he,h]
  simp [apply_ite,ite_mul]

theorem synth_norm {M : X → Y → ℝ}
    (h : ∀ r t, (∑ x, M x r * M x t) = if r = t then 1 else 0)
    (v : EuclideanSpace ℂ Y) : ‖synth M v‖ = ‖v‖ := by
  have he := LinearMap.adjoint_inner_right (synth M) v (synth M v)
  rw [synth_left_inverse h, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  have hsq : ‖v‖^2 = ‖synth M v‖^2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal] using he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.synth_norm

