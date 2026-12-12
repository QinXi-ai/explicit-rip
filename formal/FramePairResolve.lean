import FramePairBase

/-! # Resolving the common first-seed space inside each block pairing -/

open Finset
open scoped ComplexConjugate

namespace ExplicitRIP.Frame
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P Q : E →ₗ[ℂ] E}

/-- Idempotence and exact squared-norm splitting imply complex orthogonality
between the fixed vectors and the kernel. -/
lemma projector_orthogonal (hP : Assembly.Projector (fun x ↦ ‖x‖^2) P)
    {x y : E} (hx : P x = x) (hy : P y = 0) : inner ℂ x y = 0 := by
  have hz (z : E) (h : P z = 0) : (inner ℂ x z).re = 0 := by
    have he : ‖x+z‖^2 = ‖P (x+z)‖^2 + ‖x+z-P (x+z)‖^2 := hP.split _
    rw [map_add, hx, h, add_zero, add_sub_cancel_left, norm_add_sq (𝕜 := ℂ),
      RCLike.re_to_complex] at he
    linarith only [he]
  have hi := hz (Complex.I • y) (by rw [map_smul, hy, smul_zero])
  rw [inner_smul_right, Complex.I_mul_re, neg_eq_zero] at hi
  exact Complex.ext (hz y hy) hi

lemma inner_project_fixed (hP : Assembly.Projector (fun x ↦ ‖x‖^2) P)
    {x : E} (hx : P x = x) (y : E) : inner ℂ x y = inner ℂ x (P y) := by
  have hz := projector_orthogonal hP hx
    (show P (y-P y) = 0 by rw [map_sub, hP.idem, sub_self])
  rwa [inner_sub_right, sub_eq_zero] at hz

lemma inner_resolve (hP : Assembly.Projector (fun x ↦ ‖x‖^2) P)
    (hQ : Assembly.Projector (fun x ↦ ‖x‖^2) Q) (hc : Function.Commute P Q)
    {x y : E} (hx : P x = x) (hy : Q y = y) :
    inner ℂ x y = inner ℂ (Q x) (P y) := by
  have h : Q (P y) = P y := (hc y).symm.trans (congrArg P hy)
  rw [inner_project_fixed hP hx y, ← inner_conj_symm, inner_project_fixed hQ h x,
    inner_conj_symm]

variable {L R N : Type} [Fintype R] [Fintype N]

omit [Fintype N] in
lemma blockVector_map (C : N → L × R → ℝ) (τ : L) (u : R → E) (n : N)
    (P : E →ₗ[ℂ] E) :
    P (blockVector C τ u n) = blockVector C τ (fun k ↦ P (u k)) n := by
  simp only [blockVector, map_sum, map_smul]

/-- The cross block contracted against arbitrary coefficient vectors. -/
theorem pairBlock_expand (C D : N → L × R → ℝ) (τ σ : L) (u v : R → E) :
    pairBlock C D τ σ u v =
      ∑ n, ∑ k, ∑ j, (C n (τ,k) : ℂ) * (D n (σ,j) : ℂ) * inner ℂ (u k) (v j) := by
  simp only [pairBlock, blockVector, sum_inner, inner_smul_left, Complex.conj_ofReal]
  simp only [inner_sum, inner_smul_right, mul_sum, mul_assoc]

/-- Each matrix pair can be restricted to the intersection of the two seed
ranges, even on a mask chosen separately for every common coordinate. -/
theorem pairBlock_resolve (hP : Assembly.Projector (fun x ↦ ‖x‖^2) P)
    (hQ : Assembly.Projector (fun x ↦ ‖x‖^2) Q) (hc : Function.Commute P Q)
    (C D : N → L × R → ℝ) (τ σ : L) {u v : R → E}
    (hu : ∀ k, P (u k) = u k) (hv : ∀ k, Q (v k) = v k) :
    pairBlock C D τ σ u v =
      pairBlock C D τ σ (fun k ↦ Q (u k)) (fun k ↦ P (v k)) := by
  simp only [pairBlock_expand, inner_resolve hP hQ hc (hu _) (hv _)]

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.pairBlock_expand
#print axioms ExplicitRIP.Frame.pairBlock_resolve
