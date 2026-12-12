import WeightedMaskLayer
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-! # Layer sums and degree-weighted energies of a finite mask -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I : Type} [DecidableEq I]

/-- A mask restricted to two level sets. -/
def submask (M : Finset (I × I)) (P S : Finset I) :=
  M.filter fun e ↦ e.1 ∈ P ∧ e.2 ∈ S

def degree (M : Finset (I × I)) (π : I × I → I) (i : I) : ℕ :=
  (M.filter fun e ↦ π e = i).card

lemma submask_subset (M : Finset (I × I)) (P S : Finset I) :
    submask M P S ⊆ P ×ˢ S := fun _ he ↦ mem_product.mpr (mem_filter.mp he).2

lemma submask_left (M : Finset (I × I)) (P S : Finset I) :
    (submask M P S).card ≤ levelSize (degree M Prod.fst) P := by
  unfold levelSize degree
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_le_card fun e he ↦
    mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.1⟩

lemma submask_right (M : Finset (I × I)) (P S : Finset I) :
    (submask M P S).card ≤ levelSize (degree M Prod.snd) S := by
  unfold levelSize degree
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_le_card fun e he ↦
    mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.2⟩

private lemma submask_sum (M : Finset (I × I)) (P S : Finset I) (f : I × I → ℝ) :
    ∑ e ∈ submask M P S, f e = ∑ e ∈ M, incidence P e.1 * incidence S e.2 * f e := by
  rw [submask, sum_filter]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hp : e.1 ∈ P <;> by_cases hs : e.2 ∈ S <;> simp [incidence, hp, hs]

variable [Fintype I]

lemma degree_total (M : Finset (I × I)) (π : I × I → I) :
    (∑ i, degree M π i) ≤ Fintype.card I ^ 2 := by
  unfold degree
  rw [sum_card_fiberwise_eq_card_filter, sq, ← Fintype.card_prod]
  exact card_le_univ _

lemma degree_weight (M : Finset (I × I)) (π : I × I → I) (f : I → ℝ) :
    ∑ i, (degree M π i:ℝ) * f i = ∑ e ∈ M, f (π e) := by
  rw [← sum_fiberwise M π (fun e ↦ f (π e))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [degree, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun e he ↦ congrArg f (mem_filter.mp he).2.symm

/-- Integrate an arbitrary function on the edges against the block lengths.
Taking f = 1 gives the integral of the surviving edge count. -/
lemma integrate_edges (M : Finset (I × I)) (f : I × I → ℝ) {a b : I → ℝ}
    {c d : Finset I → ℝ} (hc : ∀ i, ∑ S, c S * incidence S i = a i)
    (hd : ∀ i, ∑ S, d S * incidence S i = b i) :
    (∑ P, ∑ S, c P * d S * ∑ e ∈ submask M P S, f e) =
      ∑ e ∈ M, a e.1 * b e.2 * f e := by
  calc
    _ = ∑ P, ∑ e ∈ M, ∑ S,
        c P * d S * (incidence P e.1 * incidence S e.2 * f e) := by
      simp only [submask_sum, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← hc, ← hd, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun P _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring

/-- The ordinary and weighted level sums, with the latter computed by
pulling the endpoint length onto every incident edge. -/
lemma both_level_bounds (M : Finset (I × I)) (π : I × I → I)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ c : Finset I → ℝ, (∀ S, 0 ≤ c S) ∧ (∀ i, ∑ S, c S * incidence S i = a i) ∧
      (∑ P, c P * √(P.card:ℝ)) ≤ √(2*ℓ) * √(∑ i, (a i)^2) ∧
      levelSum c (degree M π) ≤ √(2*ℓ) * √(∑ e ∈ M, (a (π e))^2) := by
  obtain ⟨c, hc, he, hb⟩ := weighted_levels a ha hℓ
  refine ⟨c, hc, he, ?_, ?_⟩
  · simpa [levelSum, levelSize] using hb (fun _ ↦ 1)
      (by simpa using Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card I))
  · have h := hb (degree M π) (degree_total M π)
    rw [degree_weight M π (fun i ↦ (a i)^2)] at h
    exact h

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.integrate_edges
#print axioms ExplicitRIP.SignTest.both_level_bounds
