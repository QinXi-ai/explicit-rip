import WeightedMaskSplit

/-! # Arbitrary real block vectors in the masked cross estimate -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [Fintype R] [Fintype N]

private def length (u : I → R → ℝ) (i : I) := √(∑ k, (u i k)^2)

private def direction (u : I → R → ℝ) (i : I) (k : R) := u i k / length u i

private lemma length_sq (u : I → R → ℝ) (i : I) :
    length u i ^ 2 = ∑ k, (u i k)^2 :=
  sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma direction_unit (u : I → R → ℝ) : BlockBall (direction u) := by
  intro i
  simp only [direction, div_pow, length_sq]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self_le_one _

private lemma length_mul (u : I → R → ℝ) (i : I) (k : R) :
    length u i * direction u i k = u i k := by
  by_cases h : length u i = 0
  · have h' : (u i k)^2 ≤ 0 := by
      refine (single_le_sum (f := fun k ↦ (u i k)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ k)).trans ?_
      rw [← length_sq, h]
      norm_num
    rw [h, zero_mul]
    exact (sq_eq_zero_iff.mp (le_antisymm h' (sq_nonneg _))).symm
  exact mul_div_cancel₀ _ h

omit [Fintype N] in
private lemma length_block (Z : N → I × R → ℝ) (u : I → R → ℝ) (i : I) (n : N) :
    length u i * block Z i (direction u i) n = block Z i (u i) n := by
  rw [block, mul_sum, block]
  exact sum_congr rfl fun k _ ↦ by rw [mul_left_comm, length_mul]

private lemma lengths_cross (Z Y : N → I × R → ℝ) (M : Finset (I × I))
    (u v : I → R → ℝ) :
    (∑ e ∈ M, length u e.1 * length v e.2 *
      ∑ n, block Z e.1 (direction u e.1) n * block Y e.2 (direction v e.2) n) =
      cross Z Y M u v := by
  refine sum_congr rfl fun e _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun n _ ↦ by rw [mul_mul_mul_comm, length_block, length_block]

/-- The four energies are sums over the vertices and the two endpoints of
the edges. Repeated endpoints implement degree weighting exactly. -/
theorem CrossTests.weighted_real [Fintype I] [DecidableEq I]
    {A : Finset (R → ℝ)} {ℓ : ℝ} {Z Y : N → I × R → ℝ}
    (h : CrossTests A ℓ Z Y) (ha : BlockNet A) (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (M : Finset (I × I)) (u v : I → R → ℝ) :
    |cross Z Y M u v| ≤
      1024 * maskBound ℓ (Fintype.card R) (Fintype.card N)
        (∑ i, ∑ k, (u i k)^2) (∑ e ∈ M, ∑ k, (u e.1 k)^2)
        (∑ j, ∑ k, (v j k)^2) (∑ e ∈ M, ∑ k, (v e.2 k)^2) := by
  have hh := h.weighted_directions ha hℓ M (direction_unit u) (direction_unit v)
    (length u) (length v) (fun _ ↦ sqrt_nonneg _) (fun _ ↦ sqrt_nonneg _)
  simpa only [lengths_cross, length_sq] using hh

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.CrossTests.weighted_real
