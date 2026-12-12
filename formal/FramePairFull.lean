import WeightedMask
import SignTestGramNorm

/-! # Complete second-seed pairings on complex direct sums -/

open Finset Real
open scoped ComplexConjugate

namespace ExplicitRIP.SignTest
noncomputable section

variable {ι L R N J : Type} [Fintype ι] [Fintype L] [Fintype R] [Fintype N] [Fintype J]

def cmv (C : N → ι → ℝ) (x : ι → ℂ) (n : N) : ℂ := ∑ j, (C n j:ℂ) * x j

omit [Fintype N] in
lemma cmv_re (C : N → ι → ℝ) (x : ι → ℂ) (n : N) :
    (cmv C x n).re = mv C (fun j ↦ (x j).re) n := by
  simp [cmv, mv, Complex.re_sum]

omit [Fintype N] in
lemma cmv_im (C : N → ι → ℝ) (x : ι → ℂ) (n : N) :
    (cmv C x n).im = mv C (fun j ↦ (x j).im) n := by
  simp [cmv, mv, Complex.im_sum]

lemma complex_sq_parts (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

theorem Bounded.complex {C : N → ι → ℝ} (h : Bounded C) (x : ι → ℂ) :
    ∑ n, ‖cmv C x n‖^2 ≤ 4 * ∑ j, ‖x j‖^2 := by
  simp only [complex_sq_parts, cmv_re, cmv_im, sum_add_distrib, mul_add]
  exact add_le_add (h _) (h _)

/-- For a full mask the two seed sums are the two concatenated matrices. -/
theorem ccross_full (C D : N → L × R → ℝ) (u v : L → R → ℂ) :
    ccross C D univ u v =
      ∑ n, conj (cmv C (Function.uncurry u) n) * cmv D (Function.uncurry v) n := by
  rw [ccross, sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.sum_prod_type, cmv, cmv, Fintype.sum_prod_type, Fintype.sum_prod_type,
    map_sum, sum_mul_sum]
  rfl

private lemma cmv_family {C : N → L × R → ℝ} (h : Bounded C) (u : J → L → R → ℂ) :
    (∑ p : J × N, ‖cmv C (Function.uncurry (u p.1)) p.2‖^2) ≤
      4 * ∑ j, ∑ τ, ∑ k, ‖u j τ k‖^2 := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  exact (h.complex (Function.uncurry (u j))).trans_eq (by rw [Fintype.sum_prod_type]; rfl)

theorem full_direct_sum {C D : N → L × R → ℝ} (hC : Bounded C) (hD : Bounded D)
    (u v : J → L → R → ℂ) :
    ‖∑ j, ccross C D univ (u j) (v j)‖ ≤
      4 * √(∑ j, ∑ τ, ∑ k, ‖u j τ k‖^2) * √(∑ j, ∑ σ, ∑ k, ‖v j σ k‖^2) := by
  let f (p : J × N) := cmv C (Function.uncurry (u p.1)) p.2
  let g (p : J × N) := cmv D (Function.uncurry (v p.1)) p.2
  have he : ∑ j, ccross C D univ (u j) (v j) = ∑ p, conj (f p) * g p := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ ↦ ccross_full C D _ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  refine (sum_mul_le_sqrt_mul_sqrt _ (fun p ↦ ‖f p‖) (fun p ↦ ‖g p‖)).trans ?_
  refine (mul_le_mul (sqrt_le_sqrt (cmv_family hC u)) (sqrt_le_sqrt (cmv_family hD v))
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    mul_mul_mul_comm, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 4), mul_assoc]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.Bounded.complex
#print axioms ExplicitRIP.SignTest.full_direct_sum
