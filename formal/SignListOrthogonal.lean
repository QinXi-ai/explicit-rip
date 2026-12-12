import SignListTotal

/-! # Real flat bases and their complex extensions -/

open Finset Real ExplicitRIP.SignTest
open scoped Matrix

namespace ExplicitRIP.SignList
noncomputable section

variable {I X : Type} [Fintype X] [DecidableEq X] {W : X → X → ℝ}

/-- The i-th signed copy of the same flat matrix. -/
def signed (W : X → X → ℝ) (σ : I × X → Bool) (i : I) (x s : X) := entry W σ x (i,s)

theorem FlatOrthogonal.signed (hW : FlatOrthogonal W) (σ : I × X → Bool) (i : I) :
    FlatOrthogonal (SignList.signed W σ i) := by
  have hs (x s t : X) :
      SignList.signed W σ i x s * SignList.signed W σ i x t = W x s * W x t := by
    simp only [SignList.signed, entry, sign]
    split <;> simp
  constructor
  · intro x y
    rw [sq, hs, ← sq, hW.flat]
  · intro y z
    simp only [hs, hW.orth]

/-- Column orthogonality of a finite square matrix gives row orthogonality. -/
theorem FlatOrthogonal.transpose (hW : FlatOrthogonal W) :
    FlatOrthogonal (fun y x ↦ W x y) := by
  let A : Matrix X X ℝ := Matrix.of W
  have h : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hW.orth i j
  have h' := mul_eq_one_comm.mp h
  refine ⟨fun x y ↦ hW.flat y x, fun i j ↦ ?_⟩
  have he := congrArg (fun M : Matrix X X ℝ ↦ M i j) h'
  simpa only [Matrix.mul_apply, Matrix.one_apply, A, Matrix.transpose_apply, Matrix.of_apply] using he

theorem FlatOrthogonal.orthC (hW : FlatOrthogonal W) (s t : X) :
    (∑ x, (W x s : ℂ) * (W x t : ℂ)) = if s = t then 1 else 0 := by
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, hW.orth]
  split <;> simp

theorem FlatOrthogonal.column_unit (hW : FlatOrthogonal W) (s : X) :
    (∑ x, ‖(W x s : ℂ)‖^2) = 1 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [sq, ↓reduceIte] using hW.orth s s

/-- Analysis coefficients with respect to the columns of W. -/
def coeff (W : X → X → ℝ) (f : X → ℂ) (s : X) := ∑ x, f x * (W x s : ℂ)

theorem FlatOrthogonal.expand (hW : FlatOrthogonal W) (f : X → ℂ) (x : X) :
    (∑ s, coeff W f s * (W x s : ℂ)) = f x := by
  simp only [coeff, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hW.transpose.orthC]
  simp [mul_ite]

theorem FlatOrthogonal.parseval (hW : FlatOrthogonal W) (f : X → ℂ) :
    (∑ s, ‖coeff W f s‖^2) = ∑ x, ‖f x‖^2 := by
  have hn (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  simp only [hn, coeff, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, sum_add_distrib]
  exact congrArg₂ (· + ·)
    (by simpa only [mul_comm] using hW.transpose.isometry (fun x ↦ (f x).re))
    (by simpa only [mul_comm] using hW.transpose.isometry (fun x ↦ (f x).im))

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.transpose
#print axioms ExplicitRIP.SignList.FlatOrthogonal.parseval

