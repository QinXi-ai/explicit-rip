import SignListEntropy

/-! # One-sided differences and the entropy bound for exponentials -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Only downward differences from the current sign vector are charged. -/
def GradientBound (F : (ι → Bool) → ℝ) (v : ℝ) : Prop :=
  ∀ σ, (∑ i, (max (F σ - F (flipAt i σ)) 0)^2) ≤ 4*v^2

private lemma max_scale {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    max (u*x - u*y) 0 = u * max (x-y) 0 := by
  rw [← mul_sub, mul_max_of_nonneg _ _ hu, mul_zero]

private lemma exp_pair {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    relative (exp (u*x)) ((exp (u*x) + exp (u*y))/2) +
        relative (exp (u*y)) ((exp (u*x) + exp (u*y))/2) ≤
      u^2/2 * (exp (u*x) * (max (x-y) 0)^2) + u^2/2 * (exp (u*y) * (max (y-x) 0)^2) := by
  refine (relative_pair _ _).trans_eq ?_
  rw [max_scale hu, max_scale hu]
  ring

lemma local_entropy_exp (F : (ι → Bool) → ℝ) {u : ℝ} (hu : 0 ≤ u) (i : ι) :
    localEntropy i (fun σ ↦ exp (u*F σ)) ≤
      avg (fun σ ↦ u^2/2 * (exp (u*F σ) * (max (F σ - F (flipAt i σ)) 0)^2)) := by
  unfold localEntropy
  rw [← avg_pair i, ← avg_pair i (fun σ ↦
    u^2/2 * (exp (u*F σ) * (max (F σ - F (flipAt i σ)) 0)^2))]
  refine avg_mono fun σ ↦ ?_
  conv_lhs => rw [pairAvg]
  conv_rhs => rw [pairAvg]
  simp only [pairAvg_invariant, flipAt_twice]
  exact div_le_div_of_nonneg_right (exp_pair hu (F σ) (F (flipAt i σ))) (by norm_num)

theorem entropy_exp {F : (ι → Bool) → ℝ} {v u : ℝ} (hF : GradientBound F v)
    (hu : 0 ≤ u) :
    entropy (fun σ ↦ exp (u*F σ)) ≤ 2*v^2*u^2 * avg (fun σ ↦ exp (u*F σ)) := by
  refine (tensorization _ (fun _ ↦ exp_pos _)).trans ?_
  refine (sum_le_sum fun i _ ↦ local_entropy_exp F hu i).trans ?_
  rw [← avg_sum univ (fun i σ ↦ u^2/2 *
    (exp (u*F σ) * (max (F σ - F (flipAt i σ)) 0)^2)), ← avg_mul]
  refine avg_mono fun σ ↦ ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hF σ) (exp_pos _).le) (by positivity)).trans_eq ?_
  ring

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.entropy_exp

