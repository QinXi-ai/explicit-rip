import SignListLift

/-! # Identifying a one-factor projector with the range of a flat insertion -/

open Finset Function

namespace ExplicitRIP.SignList
noncomputable section

variable {B I X U : Type} [DecidableEq B] [Fintype B]

private lemma tensor_factor (A : B → X → X → ℝ) (b : B) (p q : B → X) :
    tensor A p q = A b (p b) (q b) * ∏ j ∈ univ.erase b, A j (p j) (q j) :=
  (mul_prod_erase _ _ (mem_univ b)).symm

private lemma tensor_update (A : B → X → X → ℝ) (b : B) (p q : B → X) (x : X) :
    tensor A (update p b x) q = A b x (q b) * ∏ j ∈ univ.erase b, A j (p j) (q j) := by
  rw [tensor_factor A b, update_self]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]

variable [Fintype X] [DecidableEq X] {W : X → X → ℝ}

private lemma site_column (A : B → X → X → ℝ) (b : B) (hA : FlatOrthogonal (A b))
    (p q : B → X) (t : X) :
    (∑ x, (tensor A (update p b x) q : ℂ) * (A b x t : ℂ)) * (A b (p b) t : ℂ) =
      if q b = t then (tensor A p q : ℂ) else 0 := by
  let r := ∏ j ∈ univ.erase b, A j (p j) (q j)
  have he (x : X) :
      (tensor A (update p b x) q : ℂ) * (A b x t : ℂ) =
        (A b x (q b) : ℂ) * (A b x t : ℂ) * (r : ℂ) := by
    rw [tensor_update, Complex.ofReal_mul, mul_right_comm]
  simp only [he, ← sum_mul, hA.orthC]
  rw [tensor_factor A b p q, Complex.ofReal_mul]
  split
  · next h => rw [h, one_mul, mul_comm]
  · rw [zero_mul,zero_mul]

variable [Fintype U] [DecidableEq U]

/-- Every inserted column belongs to its designated seed space and is
annihilated by every other seed projector in the same decomposition. -/
theorem FlatOrthogonal.seed_lift_cross (hW : FlatOrthogonal W)
    (e : ∀ b : B, U ≃ Other b X) (σ : I × X → Bool) (a : B × I) (s t : X)
    (v : EuclideanSpace ℂ U) :
    seedProj W σ a t (seedLift e W σ a s v) =
      if s = t then seedLift e W σ a s v else 0 := by
  let V := SignList.signed W σ a.2
  let S := seedEntry e W σ a s
  apply PiLp.ext
  intro p
  have hA : FlatOrthogonal (factors W σ a a.1) := by
    simpa only [factors, ↓reduceIte] using hW.signed σ a.2
  have hc (r : U) :
      (∑ x, (S (update p a.1 x) r : ℂ) * (V x t : ℂ)) * (V (p a.1) t : ℂ) =
        if s = t then (S p r : ℂ) else 0 := by
    have h := site_column _ _ hA p (glue a.1 s (e a.1 r)) t
    rw [glue_self] at h
    simpa only [S, seedEntry, V, factors, ↓reduceIte] using h
  have hterm (r : U) :
      (∑ x, (S (update p a.1 x) r : ℂ) * v r * (V x t : ℂ) * (V (p a.1) t : ℂ)) =
        (if s = t then (S p r : ℂ) else 0) * v r := by
    rw [← hc, sum_mul, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  change siteProj V a.1 t (synth S v) p = (if s = t then synth S v else 0) p
  rw [siteProj_apply]
  simp only [synth_apply, sum_mul]
  rw [sum_comm]
  simp only [hterm]
  by_cases hs : s = t
  · simp only [ite_eq_left hs, synth_apply]
  · simp [hs]

theorem FlatOrthogonal.seed_lift_range (hW : FlatOrthogonal W)
    (e : ∀ b : B, U ≃ Other b X) (σ : I × X → Bool) (a : B × I) (s : X)
    (v : EuclideanSpace ℂ U) :
    seedProj W σ a s (seedLift e W σ a s v) = seedLift e W σ a s v := by
  rw [hW.seed_lift_cross, ite_eq_left rfl]

/-- The local coordinate formula is exactly S S*. -/
theorem FlatOrthogonal.seed_eq_lift (hW : FlatOrthogonal W)
    (e : ∀ b : B, U ≃ Other b X) (σ : I × X → Bool) (a : B × I) (t : X) :
    seedProj W σ a t =
      (seedLift e W σ a t).comp (LinearMap.adjoint (seedLift e W σ a t)) := by
  apply LinearMap.ext
  intro w
  conv_lhs => rw [← hW.seed_lift_resolution e σ a w]
  rw [map_sum]
  simp only [hW.seed_lift_cross, Fintype.sum_ite_eq', LinearMap.comp_apply]

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_lift_range
#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_eq_lift

