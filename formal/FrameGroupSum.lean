import AssemblyPair

/-! # Summation over ordered pairs of distinct batches -/

open Finset Real ExplicitRIP.Assembly
open scoped Classical ComplexConjugate

namespace ExplicitRIP.Frame
noncomputable section

variable {K : Type} [Fintype K] {targets : K → Finset K}

theorem sum_targets_swap {A : Type*} [AddCommMonoid A]
    (hs : ∀ g a, a ∈ targets g ↔ g ∈ targets a) (f : K → K → A) :
    (∑ g, ∑ a ∈ targets g, f a g) = ∑ g, ∑ a ∈ targets g, f g a := by
  have he (g) (u : K → A) :
      (∑ a ∈ targets g, u a) = ∑ a, if a ∈ targets g then u a else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun g _ ↦ ?_
  simp only [hs g a]

/-- The first energy can vary with the outgoing direction. Use symmetry
before summing it over all targets of the same source. -/
theorem sum_products (hs : ∀ g a, a ∈ targets g ↔ g ∈ targets a)
    {x y : K → K → ℝ} (hx : ∀ a g, 0 ≤ x a g) (hy : ∀ g a, 0 ≤ y g a)
    {w : K → ℝ} (hw : ∀ a, 0 ≤ w a)
    {C X Y : ℝ} (hc : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx' : ∀ a, ∑ g ∈ targets a, x a g ≤ X * w a)
    (hy' : ∀ g, ∑ a ∈ targets g, y g a ≤ Y * w g)
    {f : K → K → ℂ}
    (hf : ∀ g, ∀ a ∈ targets g, ‖f a g‖ ≤ C * √(x a g) * √(y g a)) :
    (∑ g, ∑ a ∈ targets g, ‖f a g‖) ≤ C * √X * √Y * ∑ a, w a := by
  have h₁ (g) : (∑ a ∈ targets g, ‖f a g‖) ≤
      C * (√(∑ a ∈ targets g, x a g) * √(∑ a ∈ targets g, y g a)) := by
    refine (sum_le_sum (hf g)).trans ?_
    simp only [mul_assoc, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (roots_sum (fun a _ ↦ hx a g) (fun a _ ↦ hy g a)) hc
  refine (sum_le_sum (s:=univ) (fun g _ ↦ h₁ g)).trans ?_
  rw [← mul_sum]
  have h₂ := roots_sum (S:=univ)
    (a:=fun g ↦ ∑ a ∈ targets g, x a g) (b:=fun g ↦ ∑ a ∈ targets g, y g a)
    (fun g _ ↦ sum_nonneg fun a _ ↦ hx a g)
    (fun g _ ↦ sum_nonneg fun a _ ↦ hy g a)
  refine (mul_le_mul_of_nonneg_left h₂ hc).trans ?_
  rw [sum_targets_swap hs x]
  have h₃ : 0 ≤ ∑ a, w a := sum_nonneg (fun a _ ↦ hw a)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (sqrt_le_sqrt (sum_le_sum fun a _ ↦ hx' a))
    (sqrt_le_sqrt (sum_le_sum fun a _ ↦ hy' a))
    (sqrt_nonneg _) (sqrt_nonneg _)) hc).trans_eq ?_
  rw [← mul_sum, ← mul_sum, sqrt_mul hX, sqrt_mul hY, mul_mul_mul_comm (√X),
    mul_self_sqrt h₃]
  ring

/-- Sum the six oriented terms. Each reversed contribution is an adjoint,
so it costs precisely the same amount after swapping source and target. -/
theorem sum_main (hs : ∀ g a, a ∈ targets g ↔ g ∈ targets a)
    {x y z t : K → K → ℂ} {F O b M Q W : ℝ}
    (hx : (∑ g, ∑ a ∈ targets g, ‖x a g‖) ≤ F * √2 * √2 * W)
    (hy : (∑ g, ∑ a ∈ targets g, ‖y a g‖) ≤ F * √2 * √(2*b) * W)
    (hz : (∑ g, ∑ a ∈ targets g, ‖z a g‖) ≤ F * √2 * √M * W)
    (ht : (∑ g, ∑ a ∈ targets g, ‖t a g‖) ≤ O * √Q * √Q * W)
    (hQ : 0 ≤ Q) :
    (∑ g, ∑ a ∈ targets g, ‖x a g + y a g + conj (y g a) +
      z a g + conj (z g a) + t a g‖) ≤
      (F * (2 + 2*√2*√(2*b) + 2*√2*√M) + Q*O) * W := by
  have h₁ (g a) : ‖x a g + y a g + conj (y g a) + z a g + conj (z g a) + t a g‖ ≤
      ‖x a g‖ + ‖y a g‖ + ‖y g a‖ + ‖z a g‖ + ‖z g a‖ + ‖t a g‖ := by
    repeat' first | exact le_rfl | exact (Complex.norm_conj _).le |
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  refine (sum_le_sum (s:=univ) (fun g _ ↦ sum_le_sum (s:=targets g)
    (fun a _ ↦ h₁ g a))).trans ?_
  simp only [sum_add_distrib]
  rw [← sum_targets_swap hs (fun a g ↦ ‖y a g‖),
    ← sum_targets_swap hs (fun a g ↦ ‖z a g‖)]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hx hy) hy) hz) hz)
    ht).trans_eq ?_
  rw [mul_assoc F (√2) (√2), mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    mul_assoc O (√Q) (√Q), mul_self_sqrt hQ]
  ring

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.sum_products
#print axioms ExplicitRIP.Frame.sum_main
