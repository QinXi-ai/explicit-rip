import WeightedMaskEdges

/-! # Integrating the three terms of the masked estimate -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I : Type} [DecidableEq I] [Fintype I]

lemma log_card_nonneg (I : Type) [Fintype I] : 0 ≤ log (Fintype.card I : ℝ) := by
  by_cases h : Fintype.card I = 0
  · simp [h]
  exact log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h)

omit [DecidableEq I] in
private lemma product_sums (c d p q s t : Finset I → ℝ) (E : Finset I → Finset I → ℝ)
    (α β : ℝ) :
    (∑ P, ∑ S, c P * d S * (α * (p P * t S + q P * s S) + β * E P S)) =
      α * ((∑ P, c P * p P) * (∑ S, d S * t S) +
        (∑ P, c P * q P) * (∑ S, d S * s S)) +
      β * (∑ P, ∑ S, c P * d S * E P S) := by
  rw [sum_mul_sum, sum_mul_sum]
  simp only [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma edge_count_sum (M : Finset (I × I)) {a b : I → ℝ} {c d : Finset I → ℝ}
    (hc : ∀ i, ∑ S, c S * incidence S i = a i)
    (hd : ∀ i, ∑ S, d S * incidence S i = b i) :
    (∑ P, ∑ S, c P * d S * ((submask M P S).card : ℝ)) ≤
      √(∑ e ∈ M, (a e.1)^2) * √(∑ e ∈ M, (b e.2)^2) := by
  have h := integrate_edges M (fun _ ↦ 1) hc hd
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  exact sum_mul_le_sqrt_mul_sqrt M (fun e ↦ a e.1) (fun e ↦ b e.2)

/-- A bound on every rectangular submask yields a weighted bound on arbitrary
nonnegative lengths a and b. No logarithm is charged on the edge-count term. -/
theorem weighted_edges (M : Finset (I × I)) (f : I × I → ℝ)
    {α β ℓ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (hf : ∀ P S, |∑ e ∈ submask M P S, f e| ≤
      α * (√(P.card:ℝ) * √(levelSize (degree M Prod.snd) S:ℝ) +
        √(levelSize (degree M Prod.fst) P:ℝ) * √(S.card:ℝ)) +
      β * (submask M P S).card)
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    |∑ e ∈ M, a e.1 * b e.2 * f e| ≤
      α * (2*ℓ) * (√(∑ i, (a i)^2) * √(∑ e ∈ M, (b e.2)^2) +
        √(∑ e ∈ M, (a e.1)^2) * √(∑ j, (b j)^2)) +
      β * (√(∑ e ∈ M, (a e.1)^2) * √(∑ e ∈ M, (b e.2)^2)) := by
  obtain ⟨c, hc, he, hu, hud⟩ := both_level_bounds M Prod.fst a ha hℓ
  obtain ⟨d, hd, he', hv, hve⟩ := both_level_bounds M Prod.snd b hb hℓ
  have hℓ' : 0 ≤ 2*ℓ := by linarith [log_card_nonneg I]
  rw [← integrate_edges M f he he']
  calc
    _ ≤ ∑ P, ∑ S, c P * d S *
        (α * (√(P.card:ℝ) * √(levelSize (degree M Prod.snd) S:ℝ) +
          √(levelSize (degree M Prod.fst) P:ℝ) * √(S.card:ℝ)) +
        β * (submask M P S).card) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P _ ↦
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ ↦ ?_))
      have hcd := mul_nonneg (hc P) (hd S)
      rw [abs_mul, abs_of_nonneg hcd]
      exact mul_le_mul_of_nonneg_left (hf P S) hcd
    _ = α * ((∑ P, c P * √(P.card:ℝ)) * levelSum d (degree M Prod.snd) +
          levelSum c (degree M Prod.fst) * (∑ S, d S * √(S.card:ℝ))) +
        β * (∑ P, ∑ S, c P * d S * ((submask M P S).card : ℝ)) :=
      product_sums c d (fun P ↦ √(P.card:ℝ)) (fun P ↦ √(levelSize (degree M Prod.fst) P:ℝ))
        (fun S ↦ √(S.card:ℝ)) (fun S ↦ √(levelSize (degree M Prod.snd) S:ℝ))
        (fun P S ↦ (submask M P S).card) α β
    _ ≤ _ := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (edge_count_sum M he he') hβ)
      have hnve : 0 ≤ levelSum d (degree M Prod.snd) :=
        sum_nonneg fun S _ ↦ mul_nonneg (hd S) (sqrt_nonneg _)
      have hnv : 0 ≤ ∑ S, d S * √(S.card:ℝ) :=
        sum_nonneg fun S _ ↦ mul_nonneg (hd S) (sqrt_nonneg _)
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hu hve hnve (by positivity))
        (mul_le_mul hud hv hnv (by positivity))) hα).trans_eq ?_
      rw [mul_mul_mul_comm (√(2*ℓ)) _ (√(2*ℓ)), mul_self_sqrt hℓ',
        mul_mul_mul_comm (√(2*ℓ)) _ (√(2*ℓ)), mul_self_sqrt hℓ']
      ring

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.weighted_edges
