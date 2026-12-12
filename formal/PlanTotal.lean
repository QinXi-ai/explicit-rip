import PlanData
import ClassMaskBounds

/-! # Summing the main terms and the errors over all ordered class pairs -/

open Finset ExplicitRIP.Geometry

namespace ExplicitRIP.RipSize.Data
noncomputable section

/-- The main contribution keeps cancellation across seeds. Only the difference
between the full and main terms uses the bound for every ordered class pair. -/
theorem classError {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (D : A → Finset A) (x y : A → B → C → A → B → C → ℂ)
    {t u : ℝ} (ht : 0 ≤ t)
    (hxy : ∀ g, ∀ a ∈ D g, ∀ s τ r σ, ‖x a s τ g r σ - y a s τ g r σ‖ ≤ t)
    (hy : (∑ g, ∑ a ∈ D g, ‖∑ s, ∑ τ, ∑ r, ∑ σ, y a s τ g r σ‖) ≤ u) :
    ‖∑ g, ∑ a ∈ D g, ∑ s, ∑ τ, ∑ r, ∑ σ, x a s τ g r σ‖ ≤
      ((Fintype.card A : ℝ) * Fintype.card B * Fintype.card C)^2 * t + u := by
  refine (norm_le_norm_sub_add _ (∑ g, ∑ a ∈ D g, ∑ s, ∑ τ, ∑ r, ∑ σ,
    y a s τ g r σ)).trans (add_le_add ?_ ?_)
  · simp only [← sum_sub_distrib]
    refine (norm_sum_le_of_le _ (fun g _ ↦ norm_sum_le_of_le _ fun a ha ↦
      norm_sum_le_of_le _ fun s _ ↦ norm_sum_le_of_le _ fun τ _ ↦
        norm_sum_le_of_le _ fun r _ ↦ norm_sum_le_of_le _ fun σ _ ↦ hxy g a ha s τ r σ)).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul]
    refine (sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_univ (D g))) (by positivity)).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    ring
  · exact (norm_sum_le_of_le _ (fun g _ ↦ norm_sum_le _ _)).trans hy

variable {F ι : Type} [Fintype F] [Fintype ι] {c : ℝ} {j E : ℕ}

lemma energy_nonneg (f : Inputs F ι j E) : 0 ≤ energy f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ signalEn_nonneg _

lemma energy_at (f : Inputs F ι j E) (a : F) (s : FirstSeed j) (τ : SecondSeed j) :
    signalEn (f a s τ) ≤ energy f :=
  calc
    _ ≤ ∑ v, signalEn (f a s v) :=
      single_le_sum (fun v _ ↦ signalEn_nonneg (f a s v)) (mem_univ τ)
    _ ≤ ∑ u, ∑ v, signalEn (f a u v) :=
      single_le_sum (fun u _ ↦ sum_nonneg fun v _ ↦ signalEn_nonneg (f a u v)) (mem_univ s)
    _ ≤ energy f := single_le_sum (fun x _ ↦ sum_nonneg fun u _ ↦
      sum_nonneg fun v _ ↦ signalEn_nonneg (f x u v)) (mem_univ a)

variable [Field F] [DecidableEq F] [Algebra (ZMod 2) F] [DecidableEq ι]
variable {d : Data F ι c j E} {I : Supports F ι j E}

def Plan.pair_bound (P : d.Plan I) (f : Inputs F ι j E) : Prop :=
  ∀ g, ∀ a ∈ d.targets g, ∀ s τ r σ,
    ‖(d.contact a s τ g r σ).full (f a s τ) (f g r σ) - P.main f a s τ g r σ‖ ≤
      32 * (smallCost (T E) (ColorPair j E) + missCost (T E) (slot E) (δ E)) *
        Real.sqrt (signalEn (f a s τ)) * Real.sqrt (signalEn (f g r σ))

private lemma costs_nonneg (j E : ℕ) :
    0 ≤ smallCost (T E) (ColorPair j E) + missCost (T E) (slot E) (δ E) := by
  unfold smallCost missCost
  positivity

lemma Plan.total (P : d.Plan I) (f : Inputs F ι j E) (h : P.pair_bound f)
    (hm : (∑ g, ∑ a ∈ d.targets g, ‖∑ s, ∑ τ, ∑ r, ∑ σ, P.main f a s τ g r σ‖) ≤
      (special c j + Q j * ordinary c j) * energy f) :
    ‖∑ g, ∑ a ∈ d.targets g, ∑ s, ∑ τ, ∑ r, ∑ σ,
      (d.contact a s τ g r σ).full (f a s τ) (f g r σ)‖ ≤ crossBudget c j * energy f := by
  let t := smallCost (T E) (ColorPair j E) + missCost (T E) (slot E) (δ E)
  have ht : 0 ≤ t := costs_nonneg j E
  have he := energy_nonneg f
  apply le_trans (classError d.targets
    (fun a s τ g r σ ↦ (d.contact a s τ g r σ).full (f a s τ) (f g r σ))
    (P.main f) (t := 32 * t * energy f) (by positivity) ?_ hm)
  · have hsmall : (G j : ℝ)^2 * t ≤ 1/(4 : ℝ)^j := by
      unfold t smallCost missCost
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
      exact d.admissible.small_error
    rw [d.hF,Fintype.card_fin,Fintype.card_fin]
    have hG : (Q j : ℝ) * K j * L j = G j := by rw [G]; push_cast; rfl
    rw [hG, crossBudget, add_mul (special c j + Q j * ordinary c j) (32/(4 : ℝ)^j), add_comm]
    refine add_le_add le_rfl ?_
    calc
      _ = 32 * ((G j : ℝ)^2 * t) * energy f := by ring
      _ ≤ 32 * (1/(4 : ℝ)^j) * energy f := by gcongr
      _ = _ := by ring
  · intro g a ha s τ r σ
    refine (h g a ha s τ r σ).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (mul_le_mul (Real.sqrt_le_sqrt (energy_at f a s τ))
      (Real.sqrt_le_sqrt (energy_at f g r σ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
    rw [← sq, Real.sq_sqrt he]

variable (d) in
theorem of_plan (h : ∀ (I : Supports F ι j E), Small I → ∀ f : Inputs F ι j E,
    (∀ g r σ, active (I g r σ) (f g r σ)) → ∃ P : d.Plan I, P.pair_bound f ∧
    (∑ g, ∑ a ∈ d.targets g, ‖∑ s, ∑ τ, ∑ r, ∑ σ, P.main f a s τ g r σ‖) ≤
      (special c j + Q j * ordinary c j) * energy f) :
    d.contact_bound := by
  intro f hf
  choose I hI hactive using hf
  obtain ⟨P,hP,hm⟩ := h I hI f hactive
  exact P.total f hP hm

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.classError
#print axioms ExplicitRIP.RipSize.Data.Plan.total
#print axioms ExplicitRIP.RipSize.Data.of_plan
