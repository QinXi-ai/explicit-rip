import SignListContact
import ClassPhysical
import ClassCut
import FrameGroupBase

/-! # Lifting atom coefficients to pointwise first-seed vectors -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Frame ExplicitRIP.Assembly
open scoped Classical

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)
variable {ι : Type} {m : ℕ} [Fintype ι]
variable (u : Free K m → ι → EuclideanSpace ℂ ι)
local notation "Input" => X → L → Geometry.Signal K m ι (U × R)
local notation "Output" => Frame.Signal K m X L ι R (EuclideanSpace ℂ T)

/-- Apply the orthogonal modulation at a point, read its l-th coordinate,
and insert each remaining R-fiber into the common first-seed space. -/
def liftSignal (a : K) (f : Input) : Output :=
  fun s τ x l k ↦ F.lift a s (coords (pointMod u (f s τ) x) l) k

lemma lift_zero (a : K) (s : X) (k : R) : F.lift a s 0 k = 0 := by
  apply PiLp.ext
  intro p
  simp [lift,liftVector,synth_apply]

theorem liftSignal_inSeed (a : K) (f : Input) :
    signalInSeed (F.P a) (F.liftSignal u a f) :=
  fun s _ _ _ k ↦ F.lift_fixed a s _ k

theorem liftSignal_cut (a : K) (f : Input) (A : X → L → V K m → Plane K m → Prop) :
    F.liftSignal u a (fun s τ ↦ keep (A s τ) (f s τ)) = signalCut A (F.liftSignal u a f) := by
  funext s τ x l k
  unfold signalCut
  by_cases h : A s τ x.2.1 (x.1,x.2.2)
  · simp only [liftSignal, pointMod, keep, h, ↓reduceIte]
  · rw [ite_eq_right h, liftSignal]
    have he : coords (pointMod u (keep (A s τ) (f s τ)) x) l = 0 := by
      funext j
      simp [coords, pointMod, atMod, keep, h]
    rw [he, F.lift_zero]

theorem liftSignal_supported (a : K) {f : Input} {Spt : X → L → V K m → Finset (Plane K m)}
    (h : ∀ s τ, supported (Spt s τ) (f s τ)) :
    signalSupported Spt (F.liftSignal u a f) := by
  intro s τ y l k x hx
  have he : coords (pointMod u (f s τ) (x.1,y,x.2)) l = 0 := by
    funext j
    have hz (i : ι) : f s τ ((x.1,y,x.2),i) = 0 := h s τ _ hx
    simp [coords, pointMod, atMod, hz]
  rw [planePart, liftSignal, he, F.lift_zero]

variable [Fintype K]

theorem liftSignal_energy (ho : ∀ x, Orthonormal ℂ (u x)) (a : K) (f : Input) :
    signalEnergy (F.liftSignal u a f) = ∑ s, ∑ τ, signalEn (f s τ) := by
  refine sum_congr rfl fun s _ ↦ sum_congr rfl fun τ _ ↦ ?_
  rw [← pointMod_energy ho (f s τ)]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [liftSignal,F.lift_energy]
  exact en_coords _

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.liftSignal_inSeed
#print axioms ExplicitRIP.SignList.FrameData.liftSignal_cut
#print axioms ExplicitRIP.SignList.FrameData.liftSignal_supported
#print axioms ExplicitRIP.SignList.FrameData.liftSignal_energy

