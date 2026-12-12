import SignListConcentration
import SignTestLinear

/-!
# Supporting linear forms for a supremum on signs

A single supporting form at each point controls all downward
differences there. This also applies when a maximizer was chosen
from the closure of the original family of forms.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {ι : Type} [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] in
lemma score_scale (z : ι → ℝ) (c : ℝ) (σ : ι → Bool) :
    score (fun i ↦ c * z i) σ = c * score z σ := by
  rw [score, score, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

lemma score_flip (z : ι → ℝ) (σ : ι → Bool) (i : ι) :
    score z σ - score z (flipAt i σ) = 2 * sign (σ i) * z i := by
  unfold score
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [flipAt_self]
    cases σ i <;> simp [sign] <;> ring
  · intro j _ hj
    rw [flipAt_other hj, sub_self]
  · simp

/-- F admits a supporting linear form with squared norm at most v²
at each vertex of the cube. -/
def Supported (F : (ι → Bool) → ℝ) (v : ℝ) : Prop :=
  ∀ σ, ∃ z : ι → ℝ, (∑ i, z i ^ 2) ≤ v^2 ∧ score z σ = F σ ∧ ∀ τ, score z τ ≤ F τ

theorem Supported.gradient {F : (ι → Bool) → ℝ} {v : ℝ} (h : Supported F v) :
    GradientBound F v := by
  intro σ
  obtain ⟨z,hz,he,hall⟩ := h σ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hd : F σ - F (flipAt i σ) ≤ 2 * sign (σ i) * z i := by
    rw [← score_flip, he]
    exact sub_le_sub_left (hall _) _
  by_cases hi : 0 ≤ F σ - F (flipAt i σ)
  · rw [max_eq_left hi]
    refine (pow_le_pow_left₀ hi hd 2).trans_eq ?_
    cases σ i <;> norm_num [sign] <;> ring
  · rw [max_eq_right (le_of_not_ge hi)]
    simp [sq_nonneg]

/-- Upper tail for a supremum represented by supporting linear forms. -/
theorem Supported.concentration {F : (ι → Bool) → ℝ} {v t : ℝ} (h : Supported F v)
    (hv : 0 < v) (ht : 0 < t) :
    avg (fun σ ↦ if avg F + t ≤ F σ then (1 : ℝ) else 0) ≤ exp (-(t^2)/(8*v^2)) :=
  SignList.concentration h.gradient hv ht

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.Supported.concentration

