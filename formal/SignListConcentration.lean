import SignListGradient
import SignListHerbst

/-! # Concentration for one-sided differences on the Boolean cube -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

section Moments
variable {α : Type} [Fintype α]

def mgf (F : α → ℝ) (u : ℝ) := avg (fun x ↦ exp (u * F x))
def tilted (F : α → ℝ) (u : ℝ) := avg (fun x ↦ exp (u * F x) * F x)

lemma mgf_pos [Nonempty α] (F : α → ℝ) (u : ℝ) : 0 < mgf F u := by
  unfold mgf avg
  exact div_pos (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty) (Nat.cast_pos.mpr Fintype.card_pos)

@[simp] lemma mgf_zero [Nonempty α] (F : α → ℝ) : mgf F 0 = 1 := by
  simp only [mgf, zero_mul, exp_zero, avg_const]

@[simp] lemma tilted_zero (F : α → ℝ) : tilted F 0 = avg F := by
  simp only [tilted, zero_mul, exp_zero, one_mul]

theorem mgf_deriv (F : α → ℝ) (u : ℝ) : HasDerivAt (mgf F) (tilted F u) u := by
  have h (x : α) (_ : x ∈ (univ : Finset α)) :
      HasDerivAt (fun y ↦ exp (y * F x)) (exp (u * F x) * F x) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (F x)).exp
  exact (HasDerivAt.fun_sum h).div_const (Fintype.card α : ℝ)

lemma entropy_mgf (F : α → ℝ) (u : ℝ) :
    entropy (fun x ↦ exp (u * F x)) = u * tilted F u - mgf F u * log (mgf F u) := by
  unfold entropy tilted mgf
  rw [← avg_mul]
  congr 2
  funext x
  rw [log_exp, mul_left_comm]

lemma exp_markov (F : α → ℝ) {u : ℝ} (hu : 0 ≤ u) (a : ℝ) :
    avg (fun x ↦ if a ≤ F x then (1 : ℝ) else 0) ≤ mgf F u / exp (u*a) := by
  rw [le_div_iff₀ (exp_pos _), mul_comm, ← avg_mul]
  refine avg_mono fun x ↦ ?_
  split
  · next h => rw [mul_one]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hu)
  · rw [mul_zero]
    exact (exp_pos _).le

end Moments

variable {ι : Type} [DecidableEq ι] [Fintype ι] {F : (ι → Bool) → ℝ} {v : ℝ}

theorem log_mgf_bound (hF : GradientBound F v) {t : ℝ} (ht : 0 < t) :
    log (mgf F t) ≤ t * avg F + 2*v^2*t^2 := by
  have hd (u : ℝ) := (mgf_deriv F u).log (mgf_pos F u).ne'
  have h (u : ℝ) (hu : 0 < u) :
      u * (tilted F u / mgf F u) - log (mgf F u) ≤ 2*v^2*u^2 := by
    apply le_of_mul_le_mul_right _ (mgf_pos F u)
    rw [sub_mul, mul_assoc u, div_mul_cancel₀ _ (mgf_pos F u).ne',
      mul_comm (log _), ← entropy_mgf]
    exact entropy_exp hF hu.le
  have hb := herbst (by simp) hd h ht
  simpa only [tilted_zero, mgf_zero, div_one] using hb

/-- This includes equality at the upper threshold. -/
theorem concentration (hF : GradientBound F v) (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    avg (fun σ ↦ if avg F + t ≤ F σ then (1 : ℝ) else 0) ≤ exp (-(t^2)/(8*v^2)) := by
  let u := t/(4*v^2)
  have hu : 0 < u := by unfold u; positivity
  have he : u * avg F + 2*v^2*u^2 - u*(avg F + t) = -(t^2)/(8*v^2) := by
    unfold u
    field_simp
    ring
  refine (exp_markov F hu.le (avg F + t)).trans ?_
  rw [← he, exp_sub]
  refine div_le_div_of_nonneg_right ?_ (exp_pos _).le
  exact (log_le_iff_le_exp (mgf_pos F u)).mp (log_mgf_bound hF hu)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.mgf_deriv
#print axioms ExplicitRIP.SignList.log_mgf_bound
#print axioms ExplicitRIP.SignList.concentration

