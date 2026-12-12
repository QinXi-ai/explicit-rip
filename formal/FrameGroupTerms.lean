import FrameGroupPair
import FrameGroupSum

/-! # The six terms on different batches, summed with their own energies -/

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

variable [CharP K 2] [DecidableEq K]

set_option maxHeartbeats 1800000 in
theorem mainTerms_estimate
    {targets : K → Finset K} (hs : ∀ g a, a ∈ targets g ↔ g ∈ targets a)
    (hb : ∀ g, ∀ a ∈ targets g, D.batch a ≠ D.batch g)
    (E J Z O : K → K → W)
    (F : K → K → Coord K m ι → S → S → L → Prop)
    (G : K → K → Coord K m ι → S → S → L → L → Prop)
    (d : K → K → Coord K m ι → S → L → ℝ)
    (hd : ∀ g a, LeftDegree (jointMask (G g a) (G a g)) (fun z ↦ d a g (swapCoord z)))
    (he : ∀ g a, RightDegree (jointMask (G g a) (G a g)) (d g a))
    (hE : ∀ g a, signalInSeed (D.P g) (E g a))
    (hJ : ∀ g a, signalInSeed (D.P g) (J g a))
    (hZ : ∀ g a, signalInSeed (D.P g) (Z g a))
    (hO : ∀ g a, signalInSeed (D.P g) (O g a))
    {w : K → ℝ} (hw : ∀ g, 0 ≤ w g)
    {b M c : ℝ} (hbn : 0 ≤ b) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hx : ∀ g, ∑ a ∈ targets g, signalEnergy (E g a) ≤ 2 * w g)
    (hy : ∀ g, ∑ a ∈ targets g, signalEnergy (J g a) ≤ 2*b * w g)
    (hz : ∀ g, ∑ a ∈ targets g, mergedEnergy (D.P a)
      (mixedInput (F g a) (a+g) (A g) (Z g a)) ≤ M * w g)
    (ht : ∀ g a, signalEnergy (O g a) ≤ w g)
    (hu : ∀ g, ∀ a ∈ targets g,
      degreeEnergy (d g a) (rightTransform (a+g) (A g) (O g a)) ≤ c * w g) :
    (∑ g, ∑ a ∈ targets g, ‖D.mainTerms A E J Z O F G a g‖) ≤
      (8 / √(Fintype.card H:ℝ) * (2 + 2*√2*√(2*b) + 2*√2*√M) +
        Fintype.card K * ordinaryFactor (Fintype.card H) ℓ (Fintype.card R)
          (Fintype.card N) c) * ∑ a, w a := by
  have hw' (g) : ∑ _a ∈ targets g, w g ≤ Fintype.card K * w g := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (hw g)
  have hℓ : 0 ≤ ℓ := by linarith [D.hℓ, SignTest.log_card_nonneg L]
  have hf : 0 ≤ 8 / √(Fintype.card H:ℝ) := by positivity
  have ho := ordinaryFactor_nonneg (h:=(Fintype.card H:ℝ)) (r:=(Fintype.card R:ℝ))
    (n:=(Fintype.card N:ℝ)) hℓ hc
  unfold mainTerms
  refine sum_main (x:=fun a g ↦ D.fullForm A a g (E a g) (E g a))
    (y:=fun a g ↦ D.fullForm A a g (E a g) (J g a))
    (z:=fun a g ↦ D.firstForm A a g (F g a) (E a g) (Z g a))
    (t:=fun a g ↦ D.maskedForm A a g (jointMask (G g a) (G a g)) (O a g) (O g a))
    hs ?_ ?_ ?_ ?_ (Nat.cast_nonneg _)
  · exact sum_products hs (x:=fun a g ↦ signalEnergy (E a g))
      (y:=fun g a ↦ signalEnergy (E g a))
      (fun _ _ ↦ signalEnergy_nonneg _) (fun _ _ ↦ signalEnergy_nonneg _)
      hw hf (by norm_num) (by norm_num) hx hx
      (fun g a ha ↦ D.fullForm_bound A (hb g a ha) (hE a g) (hE g a))
  · exact sum_products hs (x:=fun a g ↦ signalEnergy (E a g))
      (y:=fun g a ↦ signalEnergy (J g a))
      (fun _ _ ↦ signalEnergy_nonneg _) (fun _ _ ↦ signalEnergy_nonneg _)
      hw hf (by norm_num) (by positivity) hx hy
      (fun g a ha ↦ D.fullForm_bound A (hb g a ha) (hE a g) (hJ g a))
  · exact sum_products hs (x:=fun a g ↦ signalEnergy (E a g))
      (y:=fun g a ↦ mergedEnergy (D.P a) (mixedInput (F g a) (a+g) (A g) (Z g a)))
      (fun _ _ ↦ signalEnergy_nonneg _) (by intros; unfold mergedEnergy; positivity)
      hw hf (by norm_num) hM hx hz
      (fun g a ha ↦ D.firstForm_bound A (hb g a ha) (F g a) (hE a g) (hZ g a))
  · exact sum_products hs (x:=fun a _ ↦ w a) (y:=fun g _ ↦ w g)
      (fun a _ ↦ hw a) (fun g _ ↦ hw g) hw ho (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      hw' hw' (fun g a ha ↦ D.maskedForm_bound A (hb g a ha) (hd g a) (he g a)
        (hO a g) (hO g a) hc (ht a g) (ht g a) (hu a g ((hs g a).mp ha)) (hu g a ha))

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.mainTerms_estimate
