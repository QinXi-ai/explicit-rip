import SignAlgorithmBits
import SignTestGramCount

/-! # Clearing both square-root normalizations in a Gram test -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {N X : Type} [Fintype N] [Fintype X]

def dot (z : X → ℤ) (s : X → Bool) : ℤ := ∑ i, sgn (s i) * z i

def gramInt (s : N → X → Bool) (z : X → ℤ) : ℤ :=
  (∑ n, dot z (s n)^2) - (Fintype.card N : ℤ) * ∑ i, z i ^ 2

def gramOK (n m : ℕ) (t : ℤ) : Bool :=
  decide (t^2 ≤ (64 * (m : ℤ) * 256)^2 * n * m)

noncomputable def point (z : X → ℤ) (i : X) : ℝ := (z i : ℝ) / scale X

lemma dot_cast (z : X → ℤ) (s : X → Bool) :
    score (point z) s = (dot z s : ℝ) / scale X := by
  simp only [score,point,dot,Int.cast_sum,Int.cast_mul,sgn_cast,div_eq_mul_inv, sum_mul,mul_assoc]

variable [Nonempty N] [Nonempty X]

lemma gramInt_cast (s : N → X → Bool) (z : X → ℤ) :
    (gramInt s z : ℝ) =
      64 * Fintype.card X * ((Fintype.card N : ℝ) * gram (seed s) (point z)) := by
  have hx : (64 : ℝ) * Fintype.card X ≠ 0 := by positivity
  rw [gram_scale,centeredSum,mul_sum]
  simp only [dot_cast, point, div_pow,scale_sq, mul_sum,mul_sub,mul_div_cancel₀ _ hx]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,gramInt,Int.cast_sub,Int.cast_sum,
    Int.cast_pow,Int.cast_mul,Int.cast_natCast]

theorem gramOK_iff (s : N → X → Bool) (z : X → ℤ) :
    gramOK (Fintype.card N) (Fintype.card X) (gramInt s z) = true ↔
    |gram (seed s) (point z)| ≤ gramCut N X := by
  have hn : 0 < (Fintype.card N : ℝ) := by positivity
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  rw [gramOK,decide_eq_true_eq,← Int.cast_le (R:=ℝ)]
  push_cast
  rw [gramInt_cast,gramCut,← sq_le_sq₀ (abs_nonneg (gram (seed s) (point z))) (by positivity),sq_abs,
    mul_pow 256,sq_sqrt (by positivity)]
  field_simp

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.gramInt_cast
#print axioms ExplicitRIP.SignAlgorithm.gramOK_iff
