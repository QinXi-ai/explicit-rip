import SignListFrameBasis

/-!
# Centered Gram error of a complete batch

The real Gram tests control each complex fiber, with the same constant
for the real and imaginary parts. Orthogonality then adds the errors
over both the directions and any extra common coordinates.
-/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

section Sum

lemma sum_error {J : Type} [Fintype J] {x y : J → ℝ} {d : ℝ}
    (h : ∀ j, |x j - y j| ≤ d * y j) :
    |(∑ j, x j) - ∑ j, y j| ≤ d * ∑ j, y j := by
  rw [← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ h j)

theorem gram_complex {N J : Type} [Fintype N] [Fintype J] [DecidableEq J]
    {Z : N → J → ℝ} {t : ℝ} (h : GramTests (net J) t Z) (x : J → ℂ) :
    |(∑ n, ‖cmv Z x n‖^2) - ∑ j, ‖x j‖^2| ≤ 4/3 * t * ∑ j, ‖x j‖^2 := by
  simp only [complex_sq_parts, cmv_re, cmv_im, sum_add_distrib, mul_add]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (gram_all h _) (gram_all h _))

end Sum

variable {B I H X T U N L R K Z : Type}
variable [Fintype H] [Fintype T] [Fintype N] [Fintype I] [Fintype X] [Fintype U]
variable [Fintype L] [Fintype R] [DecidableEq X] [DecidableEq U] [DecidableEq L] [DecidableEq R]
variable {b : B × I → H → ℝ} {S : B × I → X → T → U → ℝ}
variable {C : B × I → N → L × R → ℝ} {ℓ : ℝ}

/-- All classes in one batch, with arbitrary complex coefficients. -/
theorem within_batch (hb : ScalarFrame b) (hS : SeedData S) (hC : FamilyTests ℓ C)
    (c : B) (w : I → X → L → U × R → ℂ) :
    |(∑ z, ‖batchAction b S C c w z‖^2) - ∑ i, ∑ s, ∑ τ, ∑ j, ‖w i s τ j‖^2| ≤
      4/3 * gramCut N (L × R) * ∑ i, ∑ s, ∑ τ, ∑ j, ‖w i s τ j‖^2 := by
  rw [batch_energy hb hS, ← batch_input_energy]
  exact sum_error fun q ↦ gram_complex (hC.gram (c,q.1)) (batchFiber w q)

variable [Fintype B] [Fintype K] [Fintype Z]

/-- Arbitrary common right coordinates and group labels. -/
theorem within_batches (hb : ScalarFrame b) (hS : SeedData S) (hC : FamilyTests ℓ C)
    (e : K ≃ B × I) (w : K → X → L → Z → U × R → ℂ) :
    |(∑ c, ∑ p, ∑ z, ‖batchAction b S C c
          (fun i s τ ↦ w (e.symm (c,i)) s τ p) z‖^2) -
        ∑ a, ∑ s, ∑ τ, ∑ p, ∑ j, ‖w a s τ p j‖^2| ≤
      4/3 * gramCut N (L × R) * ∑ a, ∑ s, ∑ τ, ∑ p, ∑ j, ‖w a s τ p j‖^2 := by
  have he :
      (∑ a, ∑ s, ∑ τ, ∑ p, ∑ j, ‖w a s τ p j‖^2) =
        ∑ c, ∑ p, ∑ i, ∑ s, ∑ τ, ∑ j, ‖w (e.symm (c,i)) s τ p j‖^2 := by
    rw [← e.symm.sum_comp (fun a ↦ ∑ s, ∑ τ, ∑ p, ∑ j, ‖w a s τ p j‖^2),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun _ _ ↦ ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [he]
  exact sum_error fun c ↦ sum_error fun p ↦ within_batch hb hS hC c
    (fun i s τ ↦ w (e.symm (c,i)) s τ p)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.gram_complex
#print axioms ExplicitRIP.SignList.within_batch
#print axioms ExplicitRIP.SignList.within_batches

