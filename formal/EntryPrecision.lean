import EntryAlgorithmSigns
import Mathlib.Data.Nat.Sqrt

/-! # Integer computation of a normalized sign at any requested precision -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open Real

def amplitude (M p : ℕ) := Nat.sqrt ((2^p)^2/M)

def numerator (M p : ℕ) (b : Bool) : ℤ :=
  if b then (amplitude M p : ℤ) else -(amplitude M p : ℤ)

theorem amplitude_interval {M : ℕ} (hM : 0 < M) (p : ℕ) :
    (amplitude M p : ℝ) ≤ (2:ℝ)^p / √(M : ℝ) ∧
      (2:ℝ)^p / √(M : ℝ) < (amplitude M p : ℝ) + 1 := by
  have h₁ : (amplitude M p)^2 * M ≤ (2^p)^2 :=
    (Nat.le_div_iff_mul_le hM).mp (Nat.sqrt_le' _)
  have h₂ : (2^p)^2 < (amplitude M p + 1)^2 * M :=
    (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_sqrt' _)
  rw [le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity), ← sq_lt_sq₀ (by positivity) (by positivity),
    mul_pow,mul_pow, Real.sq_sqrt (by positivity)]
  exact_mod_cast And.intro h₁ h₂

private lemma amplitude_error {M : ℕ} (hM : 0 < M) (p : ℕ) :
    |(amplitude M p : ℝ)/2^p - (√(M:ℝ))⁻¹| < ((2:ℝ)^p)⁻¹ := by
  obtain ⟨lo,hi⟩ := amplitude_interval hM p
  rw [show (√(M:ℝ))⁻¹ = ((2:ℝ)^p/√(M:ℝ))/2^p by field_simp,
    div_sub_div_same, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^p),
    ← one_div, div_lt_div_iff_of_pos_right (by positivity), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr lo)]
  linarith

theorem numerator_error {M : ℕ} (hM : 0 < M) (p : ℕ) (b : Bool) :
    ‖(numerator M p b : ℂ)/2^p - entry M b‖ < ((2:ℝ)^p)⁻¹ := by
  have h : ‖(amplitude M p : ℂ)/2^p - ((√(M:ℝ):ℂ))⁻¹‖ < ((2:ℝ)^p)⁻¹ := by
    have hr : ‖(((amplitude M p : ℝ)/2^p - (√(M:ℝ))⁻¹:ℝ):ℂ)‖ < ((2:ℝ)^p)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact amplitude_error hM p
    push_cast at hr
    exact hr
  cases b
  · simp only [numerator,entry,Bool.false_eq_true,ite_false,Int.cast_neg,Int.cast_natCast,
      neg_div,neg_sub_neg,norm_sub_rev _ ((amplitude M p : ℂ)/2^p)]
    exact h
  · simpa only [numerator,entry,ite_true,Int.cast_natCast] using h

def approximate {M n : ℕ} (A : Signs M n) (p : ℕ) (i : Fin M) (j : Fin n) : ℤ :=
  numerator M p (A i j)

/-- A single integer numerator and the supplied precision specify a dyadic
approximation. The RIP assertion itself concerns the exact normalization. -/
theorem approximate_error {M n : ℕ} (A : Signs M n) (p : ℕ) (i : Fin M) (j : Fin n) :
    ‖(approximate A p i j : ℂ)/2^p - normalize A i j‖ < ((2:ℝ)^p)⁻¹ :=
  numerator_error (Nat.zero_le i.val |>.trans_lt i.isLt) _ _

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.amplitude_interval
#print axioms ExplicitRIP.RipSize.Algorithm.numerator_error
#print axioms ExplicitRIP.RipSize.Algorithm.approximate
#print axioms ExplicitRIP.RipSize.Algorithm.approximate_error
