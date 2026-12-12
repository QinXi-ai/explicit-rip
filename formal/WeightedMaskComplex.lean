import WeightedMaskReal
import Mathlib.Analysis.Complex.Basic

/-! # Complex block vectors for real sign matrices -/

open Finset Real
open scoped ComplexConjugate

namespace ExplicitRIP.SignTest
noncomputable section

lemma maskBound_mono {ℓ r n U Ud V Ve U' Ud' V' Ve' : ℝ} (hℓ : 0 ≤ ℓ)
    (hU : U ≤ U') (hUd : Ud ≤ Ud') (hV : V ≤ V') (hVe : Ve ≤ Ve') :
    maskBound ℓ r n U Ud V Ve ≤ maskBound ℓ r n U' Ud' V' Ve' := by
  have hprod {a b c d : ℝ} (h : a ≤ c) (h' : b ≤ d) : √a * √b ≤ √c * √d :=
    mul_le_mul (sqrt_le_sqrt h) (sqrt_le_sqrt h') (sqrt_nonneg _) (sqrt_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hprod hU hVe)
    (hprod hUd hV)) (by positivity)) (mul_le_mul_of_nonneg_left (hprod hUd hVe) (sqrt_nonneg _))

variable {I R N : Type} [Fintype R] [Fintype N]

def cblock (Z : N → I × R → ℝ) (i : I) (u : R → ℂ) (n : N) : ℂ :=
  ∑ k, (Z n (i,k) : ℂ) * u k

/-- Complex sesquilinear form of the block mask. -/
def ccross (Z Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℂ) : ℂ :=
  ∑ e ∈ M, ∑ n, conj (cblock Z e.1 (u e.1) n) * cblock Y e.2 (v e.2) n

def component (p : ℂ → ℝ) (u : I → R → ℂ) : I → R → ℝ := fun i k ↦ p (u i k)

lemma ccross_re (Z Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℂ) :
    (ccross Z Y M u v).re = cross Z Y M (component Complex.re u) (component Complex.re v) +
      cross Z Y M (component Complex.im u) (component Complex.im v) := by
  simp only [ccross, cblock, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, neg_mul, sub_neg_eq_add, sum_add_distrib, cross, block, component]

lemma ccross_im (Z Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℂ) :
    (ccross Z Y M u v).im = cross Z Y M (component Complex.re u) (component Complex.im v) -
      cross Z Y M (component Complex.im u) (component Complex.re v) := by
  simp only [ccross, cblock, Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, neg_mul, ← sub_eq_add_neg, sum_sub_distrib, cross, block, component]

variable [Fintype I] [DecidableEq I]
variable {A : Finset (R → ℝ)} {ℓ : ℝ} {Z Y : N → I × R → ℝ}

private lemma CrossTests.component_bound (h : CrossTests A ℓ Z Y) (ha : BlockNet A)
    (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (M : Finset (I × I)) (u v : I → R → ℂ)
    {p q : ℂ → ℝ} (hp : ∀ z, |p z| ≤ ‖z‖) (hq : ∀ z, |q z| ≤ ‖z‖) :
    |cross Z Y M (component p u) (component q v)| ≤
      1024 * maskBound ℓ (Fintype.card R) (Fintype.card N)
        (∑ i, ∑ k, ‖u i k‖^2) (∑ e ∈ M, ∑ k, ‖u e.1 k‖^2)
        (∑ j, ∑ k, ‖v j k‖^2) (∑ e ∈ M, ∑ k, ‖v e.2 k‖^2) := by
  have hℓ' : 0 ≤ ℓ := by linarith [log_card_nonneg I]
  have hh {f : ℂ → ℝ} (hf : ∀ z, |f z| ≤ ‖z‖) (x : I → R → ℂ) (i : I) :
      (∑ k, (component f x i k)^2) ≤ ∑ k, ‖x i k‖^2 :=
    sum_le_sum fun k _ ↦ sq_le_sq.mpr ((hf _).trans_eq (abs_of_nonneg (norm_nonneg _)).symm)
  exact (h.weighted_real ha hℓ M _ _).trans (mul_le_mul_of_nonneg_left
    (maskBound_mono hℓ' (sum_le_sum fun i _ ↦ hh hp u i) (sum_le_sum fun e _ ↦ hh hp u e.1)
      (sum_le_sum fun i _ ↦ hh hq v i) (sum_le_sum fun e _ ↦ hh hq v e.2)) (by norm_num))

theorem CrossTests.weighted_complex (h : CrossTests A ℓ Z Y) (ha : BlockNet A)
    (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (M : Finset (I × I)) (u v : I → R → ℂ) :
    ‖ccross Z Y M u v‖ ≤
      4096 * maskBound ℓ (Fintype.card R) (Fintype.card N)
        (∑ i, ∑ k, ‖u i k‖^2) (∑ e ∈ M, ∑ k, ‖u e.1 k‖^2)
        (∑ j, ∑ k, ‖v j k‖^2) (∑ e ∈ M, ∑ k, ‖v e.2 k‖^2) := by
  have hre := Complex.abs_re_le_norm
  have him := Complex.abs_im_le_norm
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [ccross_re, ccross_im]
  refine (add_le_add (abs_add_le _ _) (abs_sub _ _)).trans ?_
  exact (add_le_add
    (add_le_add (h.component_bound ha hℓ M u v hre hre) (h.component_bound ha hℓ M u v him him))
    (add_le_add (h.component_bound ha hℓ M u v hre him) (h.component_bound ha hℓ M u v him hre))
    ).trans_eq (by ring)

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.CrossTests.weighted_complex
