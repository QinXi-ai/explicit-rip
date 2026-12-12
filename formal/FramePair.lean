import FramePairEnergy
import FramePairFull

/-! # Ordinary, merged and complete cross estimates for a pair of groups -/

open Finset Real

namespace ExplicitRIP.Frame
noncomputable section

variable {S L Z T R N : Type} [Fintype T] [Fintype S] [Fintype L] [Fintype Z]
variable [Fintype R] [Fintype N]

local notation "W" => EuclideanSpace ℂ T

variable {P Q : S → EuclideanSpace ℂ T →ₗ[ℂ] EuclideanSpace ℂ T}
variable {C D : N → L × R → ℝ} {b : ℂ} {h ℓ : ℝ}

/-- Ordinary inputs. The masks can be unrelated across the common coordinates
and both first seeds. The degree majorants are uniform in the opposite seed. -/
theorem ordinary_pair [DecidableEq L] [DecidableEq R]
    (hP : Resolution P) (hQ : Resolution Q) (hc : ∀ s r, Function.Commute (P s) (Q r))
    (hb : ‖b‖ ≤ 2 / √h) (htest : SignTest.CrossTests (SignTest.net R) ℓ C D)
    (hℓ : 1 + log (Fintype.card L:ℝ) ≤ ℓ)
    {M : Z → S → S → Finset (L × L)} {d e : Z → S → L → ℝ}
    (hd : LeftDegree M d) (he : RightDegree M e)
    {u v : S → L → Z → R → W} (hu : InSeed P u) (hv : InSeed Q v) :
    ‖pairForm b C D M u (fun _ ↦ v)‖ ≤
      8192 / √h * SignTest.maskBound ℓ (Fintype.card R) (Fintype.card N)
        (groupEnergy u) (degreeEnergy d u) (groupEnergy v) (degreeEnergy e v) := by
  have hℓ' : 0 ≤ ℓ := by linarith [SignTest.log_card_nonneg L]
  rw [pairForm_pieces hP hQ hc b C D M hu (fun _ ↦ hv), norm_mul]
  have hm := htest.weighted_mask hℓ (pieceMask M) (leftPiece Q u) (rightPiece P (fun _ ↦ v))
  rw [leftPiece_energy hQ, rightPiece_energy, mergedEnergy_const hP] at hm
  have h' := hm.trans (mul_le_mul_of_nonneg_left
    (SignTest.maskBound_mono hℓ' le_rfl (leftPiece_degree hQ hd u) le_rfl
      (rightPiece_degree hP he v)) (by norm_num))
  exact (mul_le_mul hb h' (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The source may depend on the target first seed. Summing over all second
seeds before taking norms keeps only the energy projected by that target seed. -/
theorem merged_pair (hP : Resolution P) (hQ : Resolution Q)
    (hc : ∀ s r, Function.Commute (P s) (Q r))
    (hb : ‖b‖ ≤ 2 / √h) (hC : SignTest.Bounded C) (hD : SignTest.Bounded D)
    {u : S → L → Z → R → W} {v : S → S → L → Z → R → W}
    (hu : InSeed P u) (hv : ∀ s, InSeed Q (v s)) :
    ‖pairForm b C D (fun _ _ _ ↦ univ) u v‖ ≤
      8 / √h * √(groupEnergy u) * √(mergedEnergy P v) := by
  rw [pairForm_pieces hP hQ hc b C D _ hu hv, norm_mul]
  have hfull := SignTest.full_direct_sum hC hD (leftPiece Q u) (rightPiece P v)
  rw [leftPiece_energy hQ, rightPiece_energy] at hfull
  exact (mul_le_mul hb hfull (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The complete cross estimate follows without a mask or dependence on s. -/
theorem complete_pair (hP : Resolution P) (hQ : Resolution Q)
    (hc : ∀ s r, Function.Commute (P s) (Q r))
    (hb : ‖b‖ ≤ 2 / √h) (hC : SignTest.Bounded C) (hD : SignTest.Bounded D)
    {u v : S → L → Z → R → W} (hu : InSeed P u) (hv : InSeed Q v) :
    ‖pairForm b C D (fun _ _ _ ↦ univ) u (fun _ ↦ v)‖ ≤
      8 / √h * √(groupEnergy u) * √(groupEnergy v) := by
  simpa only [mergedEnergy_const hP] using
    merged_pair hP hQ hc hb hC hD hu (v := fun _ ↦ v) (fun _ ↦ hv)

/-- The squared version of the merge bound, valid for arbitrary lifted left
inputs. In particular, a unit left input gives the factor 64/h. -/
theorem merged_pair_sq (hP : Resolution P) (hQ : Resolution Q)
    (hc : ∀ s r, Function.Commute (P s) (Q r))
    (hb : ‖b‖ ≤ 2 / √h) (hC : SignTest.Bounded C) (hD : SignTest.Bounded D)
    {u : S → L → Z → R → W} {v : S → S → L → Z → R → W}
    (hu : InSeed P u) (hv : ∀ s, InSeed Q (v s)) (hh : 0 ≤ h) :
    ‖pairForm b C D (fun _ _ _ ↦ univ) u v‖^2 ≤
      64 / h * groupEnergy u * mergedEnergy P v := by
  have hU : 0 ≤ groupEnergy u := by unfold groupEnergy; positivity
  have hV : 0 ≤ mergedEnergy P v := by unfold mergedEnergy; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) (merged_pair hP hQ hc hb hC hD hu hv) 2).trans_eq ?_
  rw [mul_pow, mul_pow, div_pow, sq_sqrt hh, sq_sqrt hU, sq_sqrt hV]
  norm_num

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.ordinary_pair
#print axioms ExplicitRIP.Frame.merged_pair
#print axioms ExplicitRIP.Frame.complete_pair
#print axioms ExplicitRIP.Frame.merged_pair_sq
