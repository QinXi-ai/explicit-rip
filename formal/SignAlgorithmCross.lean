import SignAlgorithmGram
import SignTestCross

/-! # Masked cross tests with an integer threshold and row-wise score -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {N I R : Type} [Fintype N] [Fintype R]

def blockInt (s : N → I × R → Bool) (i : I) (z : R → ℤ) (n : N) :=
  dot z (fun k ↦ s n (i,k))

def crossInt (s t : N → I × R → Bool) (M : Finset (I × I)) (u v : I → R → ℤ) : ℤ :=
  ∑ e ∈ M, ∑ n, blockInt s e.1 (u e.1) n * blockInt t e.2 (v e.2) n

def crossOK (n r p q E l : ℕ) (a : ℤ) : Bool :=
  decide (a^2 ≤ (64 * (r : ℤ) * 256)^2 * n * E * (((p : ℤ) + q) * r + E * l))

def weight (t : N → I × R → Bool) (A : Finset I) (z : R → ℤ) (v : I → R → ℤ)
    (x : N × R) := z x.2 * ∑ j ∈ A, blockInt t j (v j) x.1

variable (s t : N → I × R → Bool) (M : Finset (I × I)) (u v : I → R → ℤ)

lemma blockInt_cast (i : I) (z : R → ℤ) (n : N) :
    block (seed s) i (point z) n =
      (blockInt s i z n : ℝ) / (√(Fintype.card N : ℝ) * scale R) := by
  rw [block,blockInt,dot,Int.cast_sum,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [seed,point,Int.cast_mul,sgn_cast,div_eq_mul_inv,mul_inv]
  ring

variable [Nonempty R] [Nonempty N]

theorem crossInt_cast :
    (crossInt s t M u v : ℝ) =
      64 * Fintype.card R * Fintype.card N * cross (seed s) (seed t) M (point ∘ u) (point ∘ v) := by
  have hn : (64 : ℝ) * Fintype.card R * Fintype.card N ≠ 0 := by positivity
  simp only [crossInt,Int.cast_sum,Int.cast_mul,cross,Function.comp_apply,blockInt_cast,mul_sum]
  refine sum_congr rfl fun e _ ↦ sum_congr rfl fun n _ ↦ ?_
  rw [div_mul_div_comm,← sq,mul_pow,sq_sqrt (by positivity),scale_sq,
    mul_comm (Fintype.card N : ℝ) (64 * Fintype.card R),mul_div_cancel₀ _ hn]

theorem crossOK_iff (p q l : ℕ) :
    crossOK (Fintype.card N) (Fintype.card R) p q M.card l (crossInt s t M u v) = true ↔
      |cross (seed s) (seed t) M (point ∘ u) (point ∘ v)| ≤ cutoff N R p q M.card l := by
  have hn : 0 < (Fintype.card N : ℝ) := by positivity
  have hr : 0 < (Fintype.card R : ℝ) := by positivity
  rw [crossOK,decide_eq_true_eq,← Int.cast_le (R:=ℝ)]
  push_cast
  rw [crossInt_cast,cutoff,cost,← sq_le_sq₀
    (abs_nonneg (cross (seed s) (seed t) M (point ∘ u) (point ∘ v))) (by positivity),
    sq_abs,mul_pow 256,sq_sqrt (by positivity)]
  field_simp

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.crossInt_cast
#print axioms ExplicitRIP.SignAlgorithm.crossOK_iff
