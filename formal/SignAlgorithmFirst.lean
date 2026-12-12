import SignAlgorithmTernary
import WeightedMaskSwap

/-!
# Deterministic choice of the first sign array

The minimizing array passes the sharper analytic threshold and hence
also the rational test of the construction. The search compares only
rationals. It lists 2^(I K) arrays and uses 3^K ternary inputs per
objective evaluation. The minimizer compares two arrays at each step.
-/

open Finset Real ExplicitRIP.SignTest ExplicitRIP.SignList

namespace ExplicitRIP.SignAlgorithm

variable {I X : Type} [Fintype X] [Fintype I] [LinearOrder X] [LinearOrder I]
variable {n : ℕ} (e : X ≃ (Fin n → Bool))

def firstCandidates (I X : Type) [Fintype I] [Fintype X] [LinearOrder I] [LinearOrder X] :=
  bitVectors (indices I ×ˢ indices X)

theorem firstCandidates_length :
    (firstCandidates I X).length = 2^(Fintype.card I * Fintype.card X) := by
  simp [firstCandidates, bitVectors_length, List.length_product]

def firstSigns (I : Type) [Fintype I] [LinearOrder I] (e : X ≃ (Fin n → Bool)) : I × X → Bool :=
  minimize (ternaryWorst (walshInt e)) (fun _ ↦ false) (firstCandidates I X)

theorem firstSigns_optimal (σ : I × X → Bool) :
    worstRatio (walshInt e) (firstSigns I e) ≤ worstRatio (walshInt e) σ := by
  rw [← ternary_eq,← ternary_eq]
  refine minimize_le _ _ _ _ (bitVectors_mem _ _ ?_)
  exact fun ⟨i,x⟩ _ ↦ List.mem_product.mpr ⟨mem_indices _ i, mem_indices _ x⟩

def firstPass (e : X ≃ (Fin n → Bool)) (σ : I × X → Bool) : Bool :=
  decide (ternaryWorst (walshInt e) σ ≤ 256 * (1 + (Nat.clog 2 (Fintype.card X) : ℚ)))

omit [LinearOrder I] in
theorem firstPass_iff (σ : I × X → Bool) :
    firstPass e σ = true ↔ SignedTests (entry (walsh e) σ) (Fintype.card X)
      (256 * (1 + (Nat.clog 2 (Fintype.card X) : ℝ))) := by
  rw [firstPass, decide_eq_true_eq, ternary_eq, ← worstRatio_iff e σ (by positivity),
    ← Rat.cast_le (K:=ℝ)]
  push_cast
  rfl

variable [Nonempty X]

theorem firstSigns_tests (hI : Fintype.card I ≤ Fintype.card X) :
    SignedTests (entry (walsh e) (firstSigns I e)) (Fintype.card X)
      (121 * loss (Fintype.card X)) := by
  have ha := mul_nonneg (show (0:ℝ) ≤ 121 by norm_num) (loss_pos (Fintype.card_pos (α:=X))).le
  obtain ⟨σ,hσ⟩ := (walsh_flat e).signed_tests hI
  exact (worstRatio_iff e _ ha).mp ((Rat.cast_le.mpr (firstSigns_optimal e σ)).trans
    ((worstRatio_iff e σ ha).mpr hσ))

theorem firstSigns_pass (hI : Fintype.card I ≤ Fintype.card X) :
    firstPass e (firstSigns I e) = true := by
  rw [firstPass_iff]
  intro D hd S hs s
  refine (firstSigns_tests e hI D hd S hs s).trans ?_
  have hl : loss (Fintype.card X) ≤ 1 + (Nat.clog 2 (Fintype.card X) : ℝ) :=
    add_le_add le_rfl (log_le_clog _ Fintype.card_pos)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by norm_num) hl (loss_pos Fintype.card_pos).le (by norm_num)) (Nat.cast_nonneg _)

theorem firstSigns_total (hI : Fintype.card I ≤ Fintype.card X) :
    TotalList (entry (walsh e) (firstSigns I e)) := (firstSigns_tests e hI).total

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.firstCandidates_length
#print axioms ExplicitRIP.SignAlgorithm.firstPass_iff
#print axioms ExplicitRIP.SignAlgorithm.firstSigns_pass
#print axioms ExplicitRIP.SignAlgorithm.firstSigns_total

