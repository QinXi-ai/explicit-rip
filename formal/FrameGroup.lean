import FrameGroupTerms

/-! # Total cross contribution of the actual frame and marked line tests -/

open ExplicitRIP.Assembly
open ExplicitRIP.Geometry (Plane Marks Freq FirstHits SecondHits OnCosets)
open Finset Real ExplicitRIP.Frame
open ExplicitRIP.Geometry (V Mtx)
open scoped ComplexConjugate Classical

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H S T U N L R ι : Type} {m : ℕ}
variable [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable [Field K] [Fintype K] [Algebra (ZMod 2) K] [Fintype ι]
variable {ℓ : ℝ} (D : FrameData K B I H S T U N L R ℓ)
variable (A : K → S → L → V K m → Mtx K m)

local notation "W" => Signal K m S L ι R (EuclideanSpace ℂ T)

variable [CharP K 2] [DecidableEq K] [Nonempty S] [Nonempty L]
variable {Ω Y₁ Y₂ : Type} [Fintype Ω] [DecidableEq Y₁] [DecidableEq Y₂]
variable {b n : ℕ} {u u' δ L₁ L₂ Lm μ₁ μ₂ : ℝ}
variable {targets : K → Finset K}
variable {U₀ : K → Submodule K (V K m)}
variable {cost : K → S → L → V K m → K × V K m → ℝ}
variable {Spt : K → S → L → V K m → Finset (Plane K m)}
variable {Z₁ : S → Ω → Y₁} {Z₂ : L → V K m → Y₂}

set_option maxHeartbeats 2000000 in
/-- All ordered pairs of different batches. Only the two sampler bounds
and the geometric marks and lists enter the estimate. In particular, the
degree majorants and the projected energies are proved from these data. -/
theorem mainTerms_bound
    (hs : ∀ g a, a ∈ targets g ↔ g ∈ targets a)
    (hb : ∀ g, ∀ a ∈ targets g, D.batch a ≠ D.batch g)
    (M : ∀ g r σ y, Marks (Spt g r σ y) (targets g) g U₀ b u δ (cost g r σ y))
    (C : K → S → L → V K m → Finset (K × V K m))
    (hC : ∀ g r σ y, ((C g r σ y).card:ℝ) ≤ u' * Fintype.card (V K m))
    (h₁ : FirstHits Z₁ u L₁ μ₁) (h₂ : SecondHits Z₂ u' Lm μ₂ n)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (i : ∀ a, Freq (U₀ a) ≃ Ω) (hΩ : Fintype.card Ω ≤ n)
    (Vb : B → Submodule K (V K m)) (hU : ∀ a, U₀ a ≤ Vb (D.batch a))
    (D₁ : K → S → L → K → V K m → V K m → Finset Y₁)
    (D₂ : K → S → L → K → V K m → V K m → Y₁ → Finset Y₂)
    (hcos : ∀ g r σ y, ∀ a ∈ targets g, OnCosets (Vb (D.batch a)) (D₁ g r σ a y))
    (hD₁ : ∀ g r σ y, ∀ a ∈ targets g, ∀ p, ((D₁ g r σ a y p).card:ℝ) ≤ L₁)
    (hD₂ : ∀ g r σ y, ∀ a ∈ targets g, ∀ p c, ((D₂ g r σ a y p c).card:ℝ) ≤ L₂)
    (hB : Fintype.card S * L₂ ≤ Lm)
    {v : K → W} (hf : ∀ g, signalSupported (Spt g) (v g))
    (hv : ∀ g, signalInSeed (D.P g) (v g)) :
    let E := fun g a ↦ signalCut (specialKeep (M g) (C g) a) (v g)
    let J := fun g a ↦ signalCut (recordedKeep (M g) (C g) a) (v g)
    let Z := fun g a ↦ signalCut (mixedKeep (M g) (C g) a) (v g)
    let O := fun g a ↦ signalCut (ordinaryKeep (M g) (C g) a) (v g)
    let F := fun g a ↦ firstPass (ι:=ι) (a+g) (A g) (firstColor U₀ i Z₁) (D₁ g) a
    let G := fun g a ↦ secondPass (ι:=ι) (a+g) (A g) (firstColor U₀ i Z₁) Z₂ (D₂ g) a
    let Mix := mixedCost (listBound (Fintype.card S)) μ₁ (2*(b:ℝ)+2)
      (Fintype.card B) (Fintype.card K)
    let Ord := ordinaryFactor (Fintype.card H) ℓ (Fintype.card R) (Fintype.card N)
      (μ₂ * Fintype.card L)
    (∑ g, ∑ a ∈ targets g, ‖D.mainTerms A E J Z O F G a g‖) ≤
      (8 / √(Fintype.card H:ℝ) * (2 + 2*√2*√(2*(b:ℝ)) + 2*√2*√Mix) +
        Fintype.card K * Ord) * ∑ a, signalEnergy (v a) := by
  intro E J Z O F G Mix Ord
  let d := fun g a ↦ secondDegree (ι:=ι) (a+g) (A g) (firstColor U₀ i Z₁) Z₂ (D₂ g) a
  have hl := listBound_nonneg (Fintype.card S)
  have hM : 0 ≤ Mix := by unfold Mix mixedCost; positivity
  have ht (g) (a) (ha : a ∈ targets g) := D.direction_ne (hb g a ha)
  refine D.mainTerms_estimate A hs hb E J Z O F G d
    (fun g a ↦ jointMask_leftDegree (G g a))
    (fun g a ↦ jointMask_rightDegree (G a g))
    (fun g a ↦ (hv g).cut (specialKeep (M g) (C g) a))
    (fun g a ↦ (hv g).cut (recordedKeep (M g) (C g) a))
    (fun g a ↦ (hv g).cut (mixedKeep (M g) (C g) a))
    (fun g a ↦ (hv g).cut (ordinaryKeep (M g) (C g) a))
    (w:=fun g ↦ signalEnergy (v g)) (fun g ↦ signalEnergy_nonneg (v g))
    (Nat.cast_nonneg b) hM (mul_nonneg hμ₂ (Nat.cast_nonneg (Fintype.card L)))
    (fun g ↦ (signalCut_costs (M g) (C g) (v g)).1)
    (fun g ↦ (signalCut_costs (M g) (C g) (v g)).2.1) ?_
    (fun g a ↦ signalCut_le (ordinaryKeep (M g) (C g) a) (v g)) ?_
  · intro g
    have hm := mixed_energy (M g) (C g) h₁ hl hμ₁ (D.compress (targets g))
      (fun a _ w ↦ ((D.resolution a).energy w).le) (ht g) i Vb (fun a _ ↦ hU a)
      (D₁ g) (hcos g) (hD₁ g) (A g) (hf g)
    refine hm.trans (mul_le_mul_of_nonneg_right ?_ (signalEnergy_nonneg (v g)))
    unfold Mix mixedCost
    have hcard : ((targets g).card:ℝ) ≤ Fintype.card K := Nat.cast_le.mpr (card_le_univ _)
    gcongr
  · intro g a ha
    exact ordinary_degree (M g) (C g) h₂ hμ₂ (hC g) (ht g a ha) hΩ i Z₁ (D₂ g)
      (fun r σ y ↦ hD₂ g r σ y a ha) hB (A g) (hf g)

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.mainTerms_bound
