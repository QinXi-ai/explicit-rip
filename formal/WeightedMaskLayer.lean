import WeightedMaskPotential
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Finite level sets for real block lengths with arbitrary degree weights -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

def incidence (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

def levelSize (d : I → ℕ) (S : Finset I) : ℕ := ∑ i ∈ S, d i

def levelSum (c : Finset I → ℝ) (d : I → ℕ) : ℝ :=
  ∑ S, c S * √(levelSize d S : ℝ)

private lemma add_level (E : Finset I) (c f : Finset I → ℝ) (b : ℝ) :
    ∑ S, (c S + if S=E then b else 0) * f S = (∑ S, c S * f S) + b * f E := by
  simp [add_mul, sum_add_distrib, ite_mul]

/-- Peel the minimum positive height, simultaneously for every choice of
integer multiplicities. The same coefficients c work for each weighting. -/
private theorem levels (E : Finset I) (a : I → ℝ) (ha : ∀ i ∈ E, 0 ≤ a i) :
    ∃ c : Finset I → ℝ, (∀ S, 0 ≤ c S) ∧
      (∀ i, ∑ S, c S * incidence S i = a i * incidence E i) ∧
      ∀ d : I → ℕ, ∃ w : I → ℝ,
        (∑ i ∈ E, w i * √(d i : ℝ)) = √(levelSize d E : ℝ) ∧
        (∑ i ∈ E, (w i)^2) ≤ layerCost (levelSize d E) ∧
        levelSum c d = ∑ i ∈ E, w i * (√(d i : ℝ) * a i) := by
  induction E using Finset.strongInductionOn generalizing a with
  | _ E ih =>
    by_cases hE : E.Nonempty
    · obtain ⟨x, hx, hmin⟩ := E.exists_min_image a hE
      let D := E.erase x
      obtain ⟨c, hc, hc', hd⟩ := ih D (erase_ssubset hx) (fun i ↦ a i - a x)
        (fun i hi ↦ sub_nonneg.mpr (hmin i (mem_of_mem_erase hi)))
      let c' (S : Finset I) := c S + if S=E then a x else 0
      refine ⟨c', fun S ↦ add_nonneg (hc S) (by split; exact ha x hx; exact le_rfl), ?_, ?_⟩
      · intro i
        unfold c'
        rw [add_level, hc']
        by_cases h : i=x
        · simp [h]
        by_cases hi : i ∈ E <;> simp [incidence, D, h, hi]
      intro d
      obtain ⟨w, hw, hw', hwc⟩ := hd d
      obtain ⟨z, hz, hz'⟩ := layer_increment (levelSize d D) (d x)
      have he : levelSize d D + d x = levelSize d E := sum_erase_add E d hx
      rw [he] at hz hz'
      let w' (i : I) := if i=x then z else w i
      have hwx : w' x = z := by simp [w']
      have hsum (f : I → ℝ → ℝ) : (∑ i ∈ E, f i (w' i)) =
          (∑ i ∈ D, f i (w i)) + f x z := by
        rw [← sum_erase_add E _ hx, hwx]
        exact congrArg (· + f x z) (sum_congr rfl fun i hi ↦ by
          rw [show w' i = w i from ite_eq_right (mem_erase.mp hi).1])
      refine ⟨w', ?_, ?_, ?_⟩
      · rw [hsum (fun i r ↦ r * √(d i : ℝ)), hw, hz, add_sub_cancel]
      · rw [hsum (fun _ r ↦ r^2)]
        exact (add_le_add hw' le_rfl).trans hz'
      · have hc'' : levelSum c' d = levelSum c d + a x * √(levelSize d E : ℝ) :=
          add_level E c (fun S ↦ √(levelSize d S : ℝ)) (a x)
        rw [hc'', hwc, hsum (fun i r ↦ r * (√(d i : ℝ) * a i))]
        simp only [mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, hw, hz]
        ring
    · rw [not_nonempty_iff_eq_empty.mp hE]
      refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun i ↦ by simp [incidence], fun d ↦ ?_⟩
      exact ⟨fun _ ↦ 0, by simp [levelSize, layerCost, levelSum]⟩

/-- Finite layer-cake decomposition. For total multiplicity at most L² the
square-root integral costs at most √(2ℓ), where ℓ ≥ 1 + log L. -/
theorem weighted_levels (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) {ℓ : ℝ}
    (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ c : Finset I → ℝ, (∀ S, 0 ≤ c S) ∧
      (∀ i, ∑ S, c S * incidence S i = a i) ∧
      ∀ d : I → ℕ, (∑ i, d i) ≤ (Fintype.card I)^2 →
        levelSum c d ≤ √(2*ℓ) * √(∑ i, (d i:ℝ)*(a i)^2) := by
  obtain ⟨c, hc, he, hadj⟩ := levels univ a (fun i _ ↦ ha i)
  refine ⟨c, hc, fun i ↦ by simpa [incidence] using he i, fun d hd ↦ ?_⟩
  obtain ⟨w, _, hw, hwc⟩ := hadj d
  have hw' : (∑ i, (w i)^2) ≤ 2*ℓ := hw.trans (layerCost_bound hd hℓ)
  have hℓ' : 0 ≤ 2*ℓ := (sum_nonneg (fun _ _ ↦ sq_nonneg _)).trans hw'
  rw [hwc, ← sqrt_mul hℓ']
  apply le_trans (le_abs_self _)
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right hw' (sum_nonneg fun _ _ ↦ by positivity)

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.weighted_levels
