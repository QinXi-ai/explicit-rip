import CrossGeometryBase
import Mathlib.Algebra.Polynomial.Roots

/-! # Cubic trace signs and the four exceptional displacements -/

open Finset Real

namespace ExplicitRIP.Frame
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

def traceSign (x : K) : ℝ := if Algebra.trace (ZMod 2) K x = 0 then 1 else -1

@[simp] lemma traceSign_zero : traceSign (0:K) = 1 := by simp [traceSign]

@[simp] lemma traceSign_abs (x : K) : |traceSign x| = 1 := by
  unfold traceSign
  split <;> simp

lemma traceSign_complex (x : K) : (traceSign x:ℂ) = Geometry.χ x := by
  unfold traceSign Geometry.χ
  split <;> simp

lemma traceSign_add (x y : K) : traceSign (x+y) = traceSign x * traceSign y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, traceSign_complex, traceSign_complex, traceSign_complex, Geometry.χ_add]

variable [Fintype K]

lemma traceSign_sq (x : K) : traceSign (x^2) = traceSign x := by
  have h := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K) x
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at h
  rw [traceSign, traceSign, h]

lemma traceSign_sum_zero {t : K} (ht : t ≠ 0) : ∑ x, traceSign (t*x) = 0 := by
  obtain ⟨z,hz⟩ : ∃ z, Algebra.trace (ZMod 2) K (t*z) ≠ 0 := by
    by_contra! h
    exact ht ((traceForm_nondegenerate (ZMod 2) K).1 t (fun z ↦ by
      rw [Algebra.traceForm_apply, h]))
  have hs : traceSign (t*z) = -1 := ite_eq_right hz
  have h := Equiv.sum_comp (Equiv.addRight z) (fun x ↦ traceSign (t*x))
  simp only [Equiv.coe_addRight, mul_add, traceSign_add, hs, mul_neg_one, sum_neg_distrib] at h
  linarith only [h]

/-- The Frobenius map is a bijection, so the same cancellation holds with x². -/
lemma traceSign_sum_sq_zero {t : K} (ht : t ≠ 0) :
    ∑ x, traceSign (t*x^2) = 0 := by
  have h := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K).toEquiv.sum_comp
    (fun x ↦ traceSign (t*x))
  change (∑ i, traceSign (t * FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K i)) =
    ∑ i, traceSign (t*i) at h
  rwa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card, traceSign_sum_zero ht] at h

/-- The displacement coefficient after squaring the linear x term inside the
trace. No parity hypothesis on the extension degree is required. -/
def displacement (t z : K) : K := t*z + t^2*z^4

open Polynomial in
omit [Algebra (ZMod 2) K] in
theorem four_displacements [DecidableEq K] {t : K} (ht : t ≠ 0) :
    (univ.filter fun z ↦ displacement t z = 0).card ≤ 4 := by
  let P : K[X] := C t * X + C (t^2) * X^4
  have hd : P.natDegree = 4 := by
    have h₁ := natDegree_C_mul_X t ht
    have h₄ : (C (t^2) * X^4).natDegree = 4 := by
      rw [natDegree_C_mul (pow_ne_zero _ ht), natDegree_X_pow]
    exact (natDegree_add_eq_right_of_natDegree_lt (h₁.trans_lt
      ((show 1 < 4 by decide).trans_eq h₄.symm))).trans h₄
  have hp : P ≠ 0 := fun h ↦ by simp [h] at hd
  refine (card_le_degree_of_subset_roots (p := P) ?_).trans_eq hd
  intro z hz
  rw [mem_roots hp, IsRoot]
  simpa [P, displacement] using (mem_filter.mp hz).2

variable [CharP K 2]

omit [Algebra (ZMod 2) K] [Fintype K] in
private lemma cubic_diff (t w z x : K) :
    (t*x^3 + w*x) + (t*(x+z)^3 + w*(x+z)) =
      (t*z^3 + w*z) + (t*z*x^2 + t*z^2*x) := by
  rw [pow_succ (x+z) 2, CharTwo.add_sq]
  calc
    _ = (t*z^3 + w*z) + (t*z*x^2 + t*z^2*x) +
          ((t*x^3 + w*x) + (t*x^3 + w*x)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

lemma displacement_sign (t w z x : K) :
    traceSign (t*x^3 + w*x) * traceSign (t*(x+z)^3 + w*(x+z)) =
      traceSign (t*z^3+w*z) * traceSign (displacement t z * x^2) := by
  rw [← traceSign_add, cubic_diff, traceSign_add, traceSign_add (t*z*x^2), ← traceSign_sq (t*z^2*x),
    ← traceSign_add (t*z*x^2), displacement]
  congr 2
  ring

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.four_displacements
#print axioms ExplicitRIP.Frame.displacement_sign
