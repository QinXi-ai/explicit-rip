import CrossGeometryBase

/-! # Symmetric quadratic forms under the absolute trace -/

open Finset
open scoped Matrix

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] {m : ℕ}

/-- The two entries above and below the diagonal have the same contribution,
hence cancel in characteristic two. -/
theorem symmetric_quadratic [CharP K 2] {B : Mtx K m} (hB : B.IsSymm) (x : V K m) :
    x ⬝ᵥ (B *ᵥ x) = ∑ i, B i i * (x i)^2 := by
  let f (p : Fin m × Fin m) := x p.1 * (B p.1 p.2 * x p.2)
  have hoff : ∑ p ∈ (univ : Finset (Fin m)).offDiag, f p = 0 := by
    refine sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p _
      apply CharTwo.add_eq_zero.mpr
      dsimp [f]
      rw [hB.apply p.1 p.2]
      ring
    · intro p hp _ heq
      exact (mem_offDiag.mp hp).2.2 (congrArg Prod.snd heq)
    · intro p hp
      exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, (mem_offDiag.mp hp).2.2.symm⟩
  calc
    _ = ∑ p ∈ (univ : Finset (Fin m)) ×ˢ (univ : Finset (Fin m)), f p := by
      rw [sum_product]
      simp only [dotProduct, Matrix.mulVec, f, mul_sum]
    _ = _ := by
      rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _), hoff, add_zero, sum_diag]
      exact sum_congr rfl fun i _ ↦ by dsimp [f]; ring

variable [Algebra (ZMod 2) K] [Fintype K]

/-- Coordinatewise square roots of t times the diagonal. -/
def e (t : K) (B : Mtx K m) : V K m :=
  fun i ↦ (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K).symm (t*B i i)

lemma e_add (t : K) (B D : Mtx K m) : e t (B+D) = e t B + e t D := by
  funext i
  simp only [e, Matrix.add_apply, mul_add, map_add, Pi.add_apply]

lemma e_sq (t : K) (B : Mtx K m) (i : Fin m) : (e t B i)^2 = t*B i i := by
  have h := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K).apply_symm_apply (t*B i i)
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  exact h

theorem χ_quadratic [CharP K 2] (t : K) {B : Mtx K m} (hB : B.IsSymm) (x : V K m) :
    χ (t * (x ⬝ᵥ (B *ᵥ x))) = χ (e t B ⬝ᵥ x) := by
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K
  have hσ (a : K) : σ a = a^2 := by
    rw [show σ = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K from rfl,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  have h : σ (e t B ⬝ᵥ x) = t * (x ⬝ᵥ (B *ᵥ x)) := by
    rw [symmetric_quadratic hB, dotProduct, map_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, hσ, hσ, e_sq, mul_assoc]
  rw [← h, χ, χ, Algebra.trace_eq_of_algEquiv]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.symmetric_quadratic
#print axioms ExplicitRIP.Geometry.χ_quadratic
