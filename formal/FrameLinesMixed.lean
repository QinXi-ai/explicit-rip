import FrameLinesEnergy

/-! # First-color selection and projected energy in the common coordinates -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Assembly
open scoped Classical

namespace ExplicitRIP.Frame
noncomputable section

variable {K S L ι R E Y Ω J : Type} {m : ℕ}

lemma sum_plane_comm [Fintype K] [Fintype S] [Fintype L] [Fintype ι] [Fintype R]
    (T : Finset J) (v : J → S → L → V K m → ι → R → ℝ) :
    (∑ a ∈ T, ∑ r, ∑ σ, ∑ y, ∑ l, ∑ k, v a r σ y l k) =
      ∑ r, ∑ σ, ∑ y, ∑ l, ∑ k, ∑ a ∈ T, v a r σ y l k := by
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_comm

variable [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [Fintype Ω] [DecidableEq Y]
variable {g a : K} {U : K → Submodule K (V K m)}

lemma lineFourier_pointwise (P : E →ₗ[ℂ] E) (t : K) (y p X : V K m) (w : Plane K m → E) :
    lineFourier t y (lineSlice t p (pointwise P w)) X =
      P (lineFourier t y (lineSlice t p w) X) := by
  simp only [lineFourier, map_smul, map_sum]
  rfl

/-- A common-coordinate first mask is exactly the Fourier transform of
the corresponding spatial test. This equality holds before summing. -/
theorem mixed_line (ht : a+g ≠ 0)
    (i : ∀ a, Freq (U a) ≃ Ω) (Z : S → Ω → Y)
    (D : S → L → K → V K m → V K m → Finset Y)
    (B : S → L → V K m → Mtx K m) (f : Signal K m S L ι R E)
    (P : E →ₗ[ℂ] E) (s r : S) (σ : L) (z : Coord K m ι) (k : R) :
    P (mixedInput (firstPass (a+g) B (firstColor U i Z) D a) (a+g) B f s r σ z k) =
      lineFourier (a+g) z.2.1 (lineSlice (a+g) (rightIntercept (a+g) B r σ z)
        (pointwise P (tests U i Z (fun a p _ ↦ D r σ a z.2.1 p) (fun a ↦ a+g)
          z.2.1 a s (planePart f r σ z.2.1 z.2.2.2 k)))) z.1 := by
  simp only [lineFourier_pointwise, tests, testProj_multiplier ht, mem_selected,
    mixedInput, firstPass, firstColor, rightTransform_line]
  congr 2

variable [DecidableEq K] [Fintype ι] [Fintype R]

theorem mixedInput_energy (ht : a+g ≠ 0)
    (i : ∀ a, Freq (U a) ≃ Ω) (Z : S → Ω → Y)
    (D : S → L → K → V K m → V K m → Finset Y)
    (B : S → L → V K m → Mtx K m) (f : Signal K m S L ι R E)
    (P : E →ₗ[ℂ] E) (s r : S) (σ : L) :
    (∑ z, ∑ k, ‖P (mixedInput (firstPass (a+g) B (firstColor U i Z) D a)
      (a+g) B f s r σ z k)‖^2) =
      ∑ y, ∑ l, ∑ k, en (pointwise P (tests U i Z (fun a p _ ↦ D r σ a y p)
        (fun a ↦ a+g) y a s (planePart f r σ y l k))) := by
  simp only [mixed_line ht]
  refine (sum_intercept (a+g) B r σ (fun y l k p X ↦
    ‖lineFourier (a+g) y (lineSlice (a+g) p
      (pointwise P (tests U i Z (fun a p _ ↦ D r σ a y p)
        (fun a ↦ a+g) y a s (planePart f r σ y l k)))) X‖^2)).trans ?_
  simp only [plane_energy ht]

variable {T : Finset K} {b : ℕ} {u δ : ℝ}
variable {cost : S → L → V K m → K × V K m → ℝ}
variable {Spt : S → L → V K m → Finset (Plane K m)}
variable {Batch : Type} [Fintype Batch] [Fintype S] [Nonempty S] [Fintype L]

set_option maxHeartbeats 900000 in
/-- The merged input is estimated simultaneously for all targets. It uses
the true first mask and the same support marks in every identity coordinate. -/
theorem mixed_energy
    (M : ∀ r σ y, Marks (Spt r σ y) T g U b u δ (cost r σ y))
    (C : S → L → V K m → Finset (K × V K m))
    {C₀ μ Lm : ℝ} {Z : S → Ω → Y} (h : FirstHits Z u Lm μ)
    (hC : 0 ≤ C₀) (hμ : 0 ≤ μ)
    {batch : K → Batch} {P : K → S → E →ₗ[ℂ] E}
    (hc : Compress T batch P (fun v ↦ ‖v‖^2) C₀)
    (hpart : ∀ a ∈ T, ∀ v, ∑ s, ‖P a s v‖^2 ≤ ‖v‖^2)
    (ht : ∀ a ∈ T, a+g ≠ 0)
    (i : ∀ a, Freq (U a) ≃ Ω)
    (Vb : Batch → Submodule K (V K m)) (hU : ∀ a ∈ T, U a ≤ Vb (batch a))
    (D : S → L → K → V K m → V K m → Finset Y)
    (hcos : ∀ r σ y, ∀ a ∈ T, OnCosets (Vb (batch a)) (D r σ a y))
    (hD : ∀ r σ y, ∀ a ∈ T, ∀ p, ((D r σ a y p).card:ℝ) ≤ Lm)
    (B : S → L → V K m → Mtx K m)
    {f : Signal K m S L ι R E} (hf : signalSupported Spt f) :
    (∑ a ∈ T, mergedEnergy (P a)
      (mixedInput (firstPass (a+g) B (firstColor U i Z) D a) (a+g) B
        (signalCut (mixedKeep M C a) f))) ≤
      mixedCost C₀ μ (2*b+2) (Fintype.card Batch) T.card * signalEnergy f := by
  let w := fun a s r σ y l k ↦ en (pointwise (P a s)
    (tests U i Z (fun a p _ ↦ D r σ a y p) (fun a ↦ a+g) y a s
      (cut (mixedKeep M C a r σ y) (planePart f r σ y l k))))
  refine le_trans (b := ∑ a ∈ T, ∑ r, ∑ σ, ∑ y, ∑ l, ∑ k, ∑ s, w a s r σ y l k)
    (le_of_eq (sum_congr rfl fun a ha ↦ ?_)) ?_
  · rw [← sum_plane_comm univ (w a)]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ sum_congr rfl fun σ _ ↦
      mixedInput_energy (ht a ha) i Z D B (signalCut (mixedKeep M C a) f) (P a s) s r σ
  · rw [sum_plane_comm, signalEnergy_planes]
    simp only [mul_sum]
    exact sum_le_sum fun r _ ↦ sum_le_sum fun σ _ ↦ sum_le_sum fun y _ ↦
      sum_le_sum fun l _ ↦ sum_le_sum fun k _ ↦
        (M r σ y).mixed (C r σ y) h hC hμ hc hpart ht y i Vb hU
          (fun a p ↦ D r σ a y p) (hcos r σ y) (hD r σ y)
          (planePart f r σ y l k) (hf r σ y l k)

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.mixed_line
#print axioms ExplicitRIP.Frame.mixedInput_energy
#print axioms ExplicitRIP.Frame.mixed_energy
