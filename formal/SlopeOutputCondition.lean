import SlopeOutputBase

/-! # Lists chosen using side information -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω R Y : Type} [Fintype Ω] [Fintype R] [DecidableEq Y]
variable {u M L τ : ℝ} {f : R → Ω → Y}

/-- Normalize one fiber if it is large. A small fiber contributes at most
its mass for every seed. -/
private lemma conditional_hits (h : HitBound f u M L) (hu : 0 ≤ u)
    (hL : 0 ≤ L) (hτ : 0 < τ) (ν : Ω → ℝ) (hn : ∀ x, 0 ≤ ν x)
    (hm : ∀ x, ν x ≤ τ * u) (D : R → Finset Y)
    (hD : ∀ i, ((D i).card : ℝ) ≤ M) :
    (∑ i, ∑ x with f i x ∈ D i, ν x) ≤
      (∑ x, ν x) * L + τ * Fintype.card R := by
  by_cases hw : τ ≤ ∑ x, ν x
  · have hw' := hτ.trans_le hw
    have hh := h (fun x ↦ ν x / ∑ y, ν y)
      (fun x ↦ div_nonneg (hn x) hw'.le)
      (by rw [← sum_div, div_self hw'.ne'])
      (fun x ↦ (div_le_iff₀ hw').mpr ((hm x).trans (by
        rw [mul_comm u]
        exact mul_le_mul_of_nonneg_right hw hu))) D hD
    simp only [← sum_div] at hh
    rw [mul_comm _ L]
    exact ((div_le_iff₀ hw').mp hh).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (mul_nonneg (sum_nonneg fun x _ ↦ hn x) hL) ?_
  refine (sum_le_sum fun i _ ↦
    (sum_le_univ_sum_of_nonneg (s := univ.filter fun x ↦ f i x ∈ D i) hn).trans
      (le_of_not_ge hw)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

/-- The same map works simultaneously for all side information. The exceptional
mass from values of probability below τ costs at most |A| τ on average. -/
theorem HitBound.condition (h : HitBound f u M L) (hu : 0 ≤ u)
    (hL : 0 ≤ L) (hτ : 0 < τ) (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x ≤ 1) (hm : ∀ x, μ x ≤ τ * u)
    {A : Type} [Fintype A] (ψ : Ω → A) (D : R → A → Finset Y)
    (hD : ∀ i a, ((D i a).card : ℝ) ≤ M) :
    (∑ i, ∑ x with f i x ∈ D i (ψ x), μ x) ≤
      L + Fintype.card A * τ * Fintype.card R := by
  classical
  let ν : A → Ω → ℝ := fun a x ↦ if ψ x = a then μ x else 0
  have hv (a : A) : ∑ x, ν a x = fiberMass μ ψ a := by
    rw [fiberMass, sum_filter]
  have ha (a : A) := conditional_hits h hu hL hτ (ν a)
    (fun x ↦ by unfold ν; split; exact hn x; exact le_rfl)
    (fun x ↦ by unfold ν; split; exact hm x; exact mul_nonneg hτ.le hu)
    (fun i ↦ D i a) (fun i ↦ hD i a)
  calc
    _ = ∑ a, ∑ i, ∑ x with f i x ∈ D i a, ν a x := by
      rw [sum_comm (f := fun a i ↦ ∑ x with f i x ∈ D i a, ν a x)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_fiberwise (univ.filter fun x ↦ f i x ∈ D i (ψ x)) ψ μ]
      refine sum_congr rfl fun a _ ↦ ?_
      simp only [ν, ← sum_filter, filter_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext x
      by_cases hx : ψ x = a <;> simp [hx]
    _ ≤ ∑ a, ((∑ x, ν a x) * L + τ * Fintype.card R) := sum_le_sum fun a _ ↦ ha a
    _ ≤ _ := by
      simp only [sum_add_distrib, hv, ← sum_mul, sum_fiber, sum_const, card_univ,
        nsmul_eq_mul]
      exact add_le_add (mul_le_of_le_one_left hL hs) le_rfl

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.HitBound.condition
