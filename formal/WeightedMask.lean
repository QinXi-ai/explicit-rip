import WeightedMaskComplex
import WeightedMaskSwap
import SignTestNet

/-! # Weighted masks on arbitrary direct sums and identity tensor factors -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {κ I R N : Type} [Fintype κ] [Fintype I] [Fintype R] [Fintype N]
variable [DecidableEq I]

theorem lattice_blockNet (R : Type) [Fintype R] [DecidableEq R] : BlockNet (net R) :=
  ⟨net_sq, net_approx⟩

/-- The logarithm in the tested frame dominates the layer loss. -/
lemma mask_log (I : Type) [Fintype I] :
    1 + log (Fintype.card I:ℝ) ≤ 1 + (Nat.clog 2 (Fintype.card I):ℝ) := by
  by_cases h : Fintype.card I = 0
  · simp [h]
  exact add_le_add le_rfl (log_le_clog _ (Nat.pos_of_ne_zero h))

private lemma sqrt_product_sum (U V : κ → ℝ) (hU : ∀ k, 0 ≤ U k) (hV : ∀ k, 0 ≤ V k) :
    (∑ k, √(U k) * √(V k)) ≤ √(∑ k, U k) * √(∑ k, V k) := by
  simpa only [sq_sqrt (hU _), sq_sqrt (hV _)] using
    sum_mul_le_sqrt_mul_sqrt univ (fun k ↦ √(U k)) (fun k ↦ √(V k))

/-- Cauchy–Schwarz on the summands preserves the same three terms. -/
theorem sum_maskBound {ℓ r n : ℝ} (hℓ : 0 ≤ ℓ) (U Ud V Ve : κ → ℝ)
    (hU : ∀ k, 0 ≤ U k) (hUd : ∀ k, 0 ≤ Ud k)
    (hV : ∀ k, 0 ≤ V k) (hVe : ∀ k, 0 ≤ Ve k) :
    (∑ k, maskBound ℓ r n (U k) (Ud k) (V k) (Ve k)) ≤
      maskBound ℓ r n (∑ k, U k) (∑ k, Ud k) (∑ k, V k) (∑ k, Ve k) := by
  simp only [maskBound, sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (sqrt_product_sum U Ve hU hVe) (sqrt_product_sum Ud V hUd hV)) (by positivity))
    (mul_le_mul_of_nonneg_left (sqrt_product_sum Ud Ve hUd hVe) (sqrt_nonneg _))

/-- Arbitrary direct sums with a separate matrix pair and mask in every summand.
Repeating the matrix pair and mask gives the extra identity factor. -/
theorem weighted_direct_sum {A : Finset (R → ℝ)} {ℓ : ℝ} (ha : BlockNet A)
    (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ) (Z Y : κ → N → I × R → ℝ)
    (h : ∀ k, CrossTests A ℓ (Z k) (Y k)) (M : κ → Finset (I × I)) (u v : κ → I → R → ℂ) :
    ‖∑ k, ccross (Z k) (Y k) (M k) (u k) (v k)‖ ≤
      4096 * maskBound ℓ (Fintype.card R) (Fintype.card N)
        (∑ k, ∑ i, ∑ j, ‖u k i j‖^2) (∑ k, ∑ e ∈ M k, ∑ j, ‖u k e.1 j‖^2)
        (∑ k, ∑ i, ∑ j, ‖v k i j‖^2) (∑ k, ∑ e ∈ M k, ∑ j, ‖v k e.2 j‖^2) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦
    (h k).weighted_complex ha hℓ (M k) (u k) (v k)).trans ?_)
  rw [← mul_sum]
  have hℓ' : 0 ≤ ℓ := by linarith [log_card_nonneg I]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_maskBound hℓ'
  all_goals exact fun _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The weighted mask estimate using precisely the tested lattice. The identity
index k can encode both tensor coordinates and a direct sum of distinct masks. -/
theorem CrossTests.weighted_mask [DecidableEq R] {ℓ : ℝ} {Z Y : N → I × R → ℝ}
    (h : CrossTests (net R) ℓ Z Y) (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (M : κ → Finset (I × I)) (u v : κ → I → R → ℂ) :
    ‖∑ k, ccross Z Y (M k) (u k) (v k)‖ ≤
      4096 * maskBound ℓ (Fintype.card R) (Fintype.card N)
        (∑ k, ∑ i, ∑ j, ‖u k i j‖^2) (∑ k, ∑ e ∈ M k, ∑ j, ‖u k e.1 j‖^2)
        (∑ k, ∑ i, ∑ j, ‖v k i j‖^2) (∑ k, ∑ e ∈ M k, ∑ j, ‖v k e.2 j‖^2) :=
  weighted_direct_sum (lattice_blockNet R) hℓ (fun _ ↦ Z) (fun _ ↦ Y) (fun _ ↦ h) M u v

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.CrossTests.unit
#print axioms ExplicitRIP.SignTest.weighted_levels
#print axioms ExplicitRIP.SignTest.CrossTests.weighted_real
#print axioms ExplicitRIP.SignTest.CrossTests.weighted_complex
#print axioms ExplicitRIP.SignTest.weighted_direct_sum
#print axioms ExplicitRIP.SignTest.CrossTests.weighted_mask
