import SignListFrameBase

/-! # Exact connection of class Gram blocks to the common-coordinate pair form -/

open Finset ExplicitRIP.Frame ExplicitRIP.SignTest
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

variable {B I H X T U N L R : Type}
variable [Fintype U] [Fintype R]
variable (b : B × I → H → ℝ) (S : B × I → X → T → U → ℝ)
variable (C : B × I → N → L × R → ℝ)

/-- Lift the first coordinate of the class coefficients, holding the
second-seed column k fixed. -/
def liftVector [DecidableEq U] (M : T → U → ℝ) (v : U × R → ℂ) (k : R) :
    EuclideanSpace ℂ T := synth M (WithLp.toLp 2 fun i ↦ v (i,k))

lemma frame_action_factor [DecidableEq U] (a : B × I) (s : X) (τ : L)
    (v : U × R → ℂ) (h : H) (p : T) (n : N) :
    frameAction b S C a s τ v (h,p,n) = (b a h : ℂ) *
      cblock (C a) τ (fun k ↦ liftVector (S a s) v k p) n := by
  rw [frameAction, Fintype.sum_prod_type_right]
  simp only [frameEntry, Complex.ofReal_mul, cblock, liftVector, synth_apply, mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ ?_
  ring

variable [Fintype H] [Fintype T] [Fintype N]

lemma frame_gram_apply (a : B × I) (s : X) (τ : L) (g : B × I) (t : X) (υ : L)
    (v : U × R → ℂ) (j : U × R) :
    (∑ k, frameGram b S C a s τ g t υ j k * v k) =
      ∑ z, conj (frameEntry b S C a s τ z j) * frameAction b S C g t υ v z := by
  simp only [frameGram, frameAction, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

lemma frame_gram_action (a : B × I) (s : X) (τ : L) (g : B × I) (t : X) (υ : L)
    (u v : U × R → ℂ) :
    (∑ j, conj (u j) * ∑ k, frameGram b S C a s τ g t υ j k * v k) =
      ∑ z, conj (frameAction b S C a s τ u z) * frameAction b S C g t υ v z := by
  simp only [frame_gram_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  conv_rhs => rw [frameAction, map_sum, sum_mul]
  exact sum_congr rfl fun j _ ↦ by rw [map_mul]; ring

theorem frame_action_pair [DecidableEq U]
    (a : B × I) (s : X) (τ : L) (g : B × I) (t : X) (υ : L) (u v : U × R → ℂ) :
    (∑ z, conj (frameAction b S C a s τ u z) * frameAction b S C g t υ v z) =
      inner ℂ (scalarColumn b a) (scalarColumn b g) *
        pairBlock (C a) (C g) τ υ (liftVector (S a s) u) (liftVector (S g t) v) := by
  rw [scalarColumn_inner, pairBlock_coordinates, Complex.ofReal_sum, sum_mul_sum]
  simp only [Fintype.sum_prod_type,frame_action_factor,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem frame_gram_pair [DecidableEq U]
    (a : B × I) (s : X) (τ : L) (g : B × I) (t : X) (υ : L) (u v : U × R → ℂ) :
    (∑ j, conj (u j) * ∑ k, frameGram b S C a s τ g t υ j k * v k) =
      inner ℂ (scalarColumn b a) (scalarColumn b g) *
        pairBlock (C a) (C g) τ υ (liftVector (S a s) u) (liftVector (S g t) v) :=
  (frame_gram_action b S C a s τ g t υ u v).trans (frame_action_pair b S C a s τ g t υ u v)

variable {S} [DecidableEq U] [DecidableEq X] {W : X → X → ℝ}

omit [Fintype H] [Fintype N] in
theorem SeedData.lift_energy (hS : SeedData S) (a : B × I) (s : X) (v : U × R → ℂ) :
    (∑ k, ‖liftVector (S a s) v k‖^2) = ∑ j, ‖v j‖^2 := by
  classical
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [liftVector, synth_norm (M := S a s) (fun r t ↦ by simpa using hS.gram a s s r t),
    EuclideanSpace.norm_sq_eq]

omit [Fintype H] [Fintype N] [Fintype R] in
theorem FlatOrthogonal.lift_fixed [Fintype B] [DecidableEq B] [Fintype X]
    (hW : FlatOrthogonal W) (e : ∀ b : B, U ≃ Other b X) (σ : I × X → Bool)
    (a : B × I) (s : X) (v : U × R → ℂ) (k : R) :
    seedProj W σ a s (liftVector (seedEntry e W σ a s) v k) =
      liftVector (seedEntry e W σ a s) v k :=
  hW.seed_lift_range e σ a s _

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.frame_gram_pair
#print axioms ExplicitRIP.SignList.SeedData.lift_energy
#print axioms ExplicitRIP.SignList.FlatOrthogonal.lift_fixed

