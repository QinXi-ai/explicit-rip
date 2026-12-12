import FrameGroupBase
import FrameLines

/-! # Bounds for the three exact frame pairings -/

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

variable {a g : K} {u v : Signal K m S L ι R (EuclideanSpace ℂ T)}
variable [CharP K 2] [DecidableEq K]

set_option maxHeartbeats 1000000

omit [Algebra (ZMod 2) K] [DecidableEq K] [Fintype K] in
lemma direction_ne (h : D.batch a ≠ D.batch g) : a+g ≠ 0 :=
  fun hz ↦ h (congrArg D.batch (add_right_cancel (hz.trans (CharTwo.add_self_eq_zero g).symm)))

theorem fullForm_bound (h : D.batch a ≠ D.batch g)
    (hu : signalInSeed (D.P a) u) (hv : signalInSeed (D.P g) v) :
    ‖D.fullForm A a g u v‖ ≤
      8 / √(Fintype.card H:ℝ) * √(signalEnergy u) * √(signalEnergy v) := by
  have ht := D.direction_ne h
  simpa only [fullForm, maskedForm, leftTransform_energy ht, rightTransform_energy ht] using
    complete_pair (D.resolution a) (D.resolution g) (D.commute a g h)
      (D.scalar_cross h) (D.hC.bounded (D.e a)) (D.hC.bounded (D.e g))
      (hu.left (a+g) (A a)) (hv.right (a+g) (A g))

theorem firstForm_bound (h : D.batch a ≠ D.batch g)
    (F : Coord K m ι → S → S → L → Prop)
    (hu : signalInSeed (D.P a) u) (hv : signalInSeed (D.P g) v) :
    ‖D.firstForm A a g F u v‖ ≤ 8 / √(Fintype.card H:ℝ) * √(signalEnergy u) *
      √(mergedEnergy (D.P a) (mixedInput F (a+g) (A g) v)) := by
  have ht := D.direction_ne h
  simpa only [firstForm, leftTransform_energy ht] using
    merged_pair (D.resolution a) (D.resolution g) (D.commute a g h)
      (D.scalar_cross h) (D.hC.bounded (D.e a)) (D.hC.bounded (D.e g))
      (hu.left (a+g) (A a)) (hv.mixed F (a+g) (A g))

/-- Degree hypotheses on both sides use the natural coordinates of that
side. Only the common-coordinate pairing needs to interchange X and y. -/
theorem maskedForm_bound (h : D.batch a ≠ D.batch g)
    {M : Coord K m ι → S → S → Finset (L × L)} {d e : Coord K m ι → S → L → ℝ}
    (hd : LeftDegree M (fun z ↦ d (swapCoord z))) (he : RightDegree M e)
    (hu : signalInSeed (D.P a) u) (hv : signalInSeed (D.P g) v)
    {c X Y : ℝ} (hc : 0 ≤ c) (hx : signalEnergy u ≤ X) (hy : signalEnergy v ≤ Y)
    (hxd : degreeEnergy d (rightTransform (g+a) (A a) u) ≤ c * X)
    (hye : degreeEnergy e (rightTransform (a+g) (A g) v) ≤ c * Y) :
    ‖D.maskedForm A a g M u v‖ ≤
      ordinaryFactor (Fintype.card H) ℓ (Fintype.card R) (Fintype.card N) c * √X * √Y := by
  have ht := D.direction_ne h
  unfold maskedForm
  rw [add_comm g a] at hxd
  exact ordinary_pair_scale (D.resolution a) (D.resolution g) (D.commute a g h)
    (D.scalar_cross h) (D.cross h) D.hℓ hd he (hu.left (a+g) (A a))
    (hv.right (a+g) (A g)) hc ((leftTransform_energy ht (A a) u).trans_le hx)
    ((rightTransform_energy ht (A g) v).trans_le hy)
    ((leftTransform_degree (a+g) (A a) u d).trans_le hxd) hye

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.fullForm_bound
#print axioms ExplicitRIP.SignList.FrameData.firstForm_bound
#print axioms ExplicitRIP.SignList.FrameData.maskedForm_bound
