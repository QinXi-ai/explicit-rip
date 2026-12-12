import SignTestRow
import SignTestFrameBase

/-! # The Gram tail for independent normalized sign rows -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {ι N : Type} [Fintype ι] [Fintype N]

/-- Row by column multiplication. -/
def mv (Z : N → ι → ℝ) (x : ι → ℝ) (n : N) : ℝ := ∑ i, Z n i * x i

/-- A matrix with one independent sign per entry, divided by the square root
of the number of rows. -/
def seed (σ : N → ι → Bool) (n : N) (i : ι) : ℝ :=
  sign (σ n i) / √(Fintype.card N : ℝ)

def gram (Z : N → ι → ℝ) (x : ι → ℝ) : ℝ := (∑ n, mv Z x n ^ 2) - ∑ i, x i ^ 2

def GramTests (A : Finset (ι → ℝ)) (t : ℝ) (Z : N → ι → ℝ) : Prop :=
  ∀ x ∈ A, |gram Z x| ≤ t

def centeredSum (x : ι → ℝ) (σ : N → ι → Bool) : ℝ :=
  ∑ n, ((score x (σ n))^2 - ∑ i, x i^2)

lemma seed_mv (σ : N → ι → Bool) (x : ι → ℝ) (n : N) :
    mv (seed σ) x n = score x (σ n) / √(Fintype.card N : ℝ) := by
  simp only [mv, seed, score, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl (fun i _ ↦ mul_right_comm _ _ _)

lemma gram_scale [Nonempty N] (x : ι → ℝ) (σ : N → ι → Bool) :
    (Fintype.card N : ℝ) * gram (seed σ) x = centeredSum x σ := by
  have hn : (Fintype.card N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [gram, seed_mv, div_pow, sq_sqrt (Nat.cast_nonneg _), mul_sub, mul_sum,
    mul_div_cancel₀ _ hn, centeredSum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

variable [DecidableEq ι] [DecidableEq N]

lemma gram_mgf (N : Type) [Fintype N] [DecidableEq N] (x : ι → ℝ)
    (hx : ∑ i, x i^2 ≤ 1) {u : ℝ} (hu : |u| ≤ 1/8) :
    avg (fun σ : N → ι → Bool ↦ exp (u * centeredSum x σ)) ≤
      exp ((Fintype.card N : ℝ) * (64*u^2)) := by
  let f (a : ι → Bool) := exp (u * ((score x a)^2 - ∑ i, x i^2))
  have he (σ : N → ι → Bool) : exp (u * centeredSum x σ) = ∏ n, f (σ n) := by
    rw [centeredSum, mul_sum, exp_sum]
  simp_rw [he]
  rw [avg_prod (fun (_ : N) ↦ f), prod_const, card_univ, exp_natCast_mul]
  refine pow_le_pow_left₀ ?_ ((row_mgf x hx hu).trans (exp_le_exp.mpr ?_)) _
  · unfold avg
    exact div_nonneg (sum_nonneg (fun _ _ ↦ (exp_pos _).le)) (Nat.cast_nonneg _)
  · linarith only [sq_nonneg u]

/-- The Gram test of the appendix for a single point in the closed unit ball. -/
theorem gram_tail (N : Type) [Fintype N] [DecidableEq N] [Nonempty N]
    (x : ι → ℝ) (hx : ∑ i, x i^2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    avg (fun σ : N → ι → Bool ↦ if t ≤ |gram (seed σ) x| then (1 : ℝ) else 0) ≤
      2 * exp (-(Fintype.card N : ℝ)*t^2/256) := by
  have hn : 0 < (Fintype.card N : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : |t/128| ≤ 1/8 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hm := gram_mgf N x hx (u := -(t/128)) (by rw [abs_neg]; exact hu)
  rw [neg_sq] at hm
  have h := chernoff (centeredSum (N := N) x)
    (t := (Fintype.card N : ℝ)*t) (by positivity) (gram_mgf N x hx hu) hm
  have he (σ : N → ι → Bool) : ((Fintype.card N : ℝ)*t ≤ |centeredSum x σ|) ↔
      t ≤ |gram (seed σ) x| := by
    rw [← gram_scale, abs_mul, abs_of_pos hn, mul_le_mul_iff_right₀ hn]
  simp_rw [he] at h
  rwa [show (Fintype.card N : ℝ) * (64*(t/128)^2) - t/128*((Fintype.card N : ℝ)*t) =
    -(Fintype.card N : ℝ)*t^2/256 by ring] at h

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.gram_scale
#print axioms ExplicitRIP.SignTest.gram_tail
