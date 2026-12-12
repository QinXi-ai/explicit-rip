import FrameLinesEnergy
import FrameLinesMask

/-! # Actual weighted second-seed energies in the common coordinates -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Assembly
open scoped Classical

namespace ExplicitRIP.Frame
noncomputable section

variable {K S L ι R E Y₁ Y₂ Ω : Type} {m : ℕ}
variable [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
variable [Fintype S] [Fintype L] [Fintype ι] [Fintype R]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [DecidableEq K] in
/-- The left coordinates merely interchange the two frequency variables. -/
theorem leftTransform_degree (t : K) (B : S → L → V K m → Mtx K m)
    (f : Signal K m S L ι R E) (d : Coord K m ι → S → L → ℝ) :
    degreeEnergy (fun z ↦ d (swapCoord z)) (leftTransform t B f) =
      degreeEnergy d (rightTransform t B f) :=
  sum_congr rfl fun s _ ↦ sum_congr rfl fun τ _ ↦
    sum_swapCoord (fun z ↦ d z s τ * ∑ k, ‖rightTransform t B f s τ z k‖^2)

variable {T : Finset K} {g a : K} {U : K → Submodule K (V K m)} {b : ℕ} {u δ : ℝ}
variable {cost : S → L → V K m → K × V K m → ℝ}
variable {Spt : S → L → V K m → Finset (Plane K m)}
variable [Nonempty L] [Fintype Ω] [DecidableEq Y₂]
variable {u' Lm μ L' : ℝ} {n : ℕ} {Z₂ : L → V K m → Y₂}

set_option maxHeartbeats 800000 in
/-- The second test has an existential first seed. Its side information
is only the restricted frequency, even after translating the intercept. -/
theorem ordinary_degree
    (M : ∀ r σ y, Marks (Spt r σ y) T g U b u δ (cost r σ y))
    (C : S → L → V K m → Finset (K × V K m))
    (h : SecondHits Z₂ u' Lm μ n) (hμ : 0 ≤ μ)
    (hC : ∀ r σ y, ((C r σ y).card:ℝ) ≤ u' * Fintype.card (V K m))
    (ht : a+g ≠ 0) (hΩ : Fintype.card Ω ≤ n)
    (i : ∀ a, Freq (U a) ≃ Ω) (Z₁ : S → Ω → Y₁)
    (D₂ : S → L → K → V K m → V K m → Y₁ → Finset Y₂)
    (hD : ∀ r σ y p c, ((D₂ r σ a y p c).card:ℝ) ≤ L')
    (hB : Fintype.card S * L' ≤ Lm)
    (B : S → L → V K m → Mtx K m)
    {f : Signal K m S L ι R E} (hf : signalSupported Spt f) :
    degreeEnergy (secondDegree (a+g) B (firstColor U i Z₁) Z₂ D₂ a)
      (rightTransform (a+g) B (signalCut (ordinaryKeep M C a) f))
    ≤ μ * Fintype.card L * signalEnergy f := by
  rw [degreeEnergy, signalEnergy_planes]
  simp only [mul_sum]
  refine sum_le_sum fun r _ ↦ sum_le_sum fun σ _ ↦ ?_
  let ψ := fun X ↦ i a (resFreq (U a) X)
  let D := fun y p s x ↦ D₂ r σ a y p (Z₁ s x)
  refine (sum_intercept (a+g) B r σ (fun y l k p X ↦
    (Geometry.degree Z₂ ψ (D y p) X : ℝ) *
      ‖lineFourier (a+g) y (lineSlice (a+g) p
        (cut (ordinaryKeep M C a r σ y) (planePart f r σ y l k))) X‖^2)).trans_le ?_
  exact sum_le_sum fun y _ ↦ sum_le_sum fun l _ ↦ sum_le_sum fun k _ ↦
    (M r σ y).ordinary (C r σ y) h hμ (hC r σ y) ht hΩ ψ (D y)
      (fun p s x ↦ hD r σ y p (Z₁ s x)) hB y (planePart f r σ y l k) (hf r σ y l k)

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.leftTransform_degree
#print axioms ExplicitRIP.Frame.ordinary_degree
