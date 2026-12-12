import SignListSignal
import SignListPass

/-! # Compatibility of the first-seed lift with common Fourier coordinates -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Frame ExplicitRIP.Assembly
open scoped Classical ComplexConjugate

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)

lemma gram_pair (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L)
    (v w : U × R → ℂ) :
    gram (F.G a s τ g r σ) v w =
      inner ℂ (scalarColumn F.b (F.e a)) (scalarColumn F.b (F.e g)) *
      pairBlock (F.C (F.e a)) (F.C (F.e g)) τ σ (F.lift a s v) (F.lift g r w) :=
  frame_gram_pair F.b F.S F.C (F.e a) s τ (F.e g) r σ v w

variable {ι : Type} {m : ℕ} [Fintype ι]
variable (u : Free K m → ι → EuclideanSpace ℂ ι)
local notation "Input" => X → L → Geometry.Signal K m ι (U × R)
local notation "Output" => Frame.Signal K m X L ι R (EuclideanSpace ℂ T)
variable [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (A : K → X → L → V K m → Mtx K m)

/-- The Fourier transform acts only on points. Insertion of the
frame coordinate therefore commutes with the transform. -/
theorem lift_fourier (t : K) (B₀ : V K m → Mtx K m) (a : K) (s : X)
    (f : Geometry.Signal K m ι (U × R)) (x y p : V K m) (l : ι) (k : R) :
    common t B₀ (fun w ↦ F.lift a s (coords (pointMod u f w) l) k) x y p =
      F.lift a s (coords (clsFourier t B₀ u f x y p) l) k := by
  apply PiLp.ext
  intro j
  simp only [common,lineFourier,lift,liftVector,synth_apply,coords,clsFourier,
    PiLp.smul_apply,WithLp.ofLp_sum,Finset.sum_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- One summand of the ordered group form, with all auxiliary coordinates
contracted except the common point, intercept, and modulation index. -/
def pairEntry (a g : K) (v w : Output) (s : X) (τ : L) (r : X) (σ : L) (z : Coord K m ι) :=
  inner ℂ (scalarColumn F.b (F.e a)) (scalarColumn F.b (F.e g)) *
    pairBlock (F.C (F.e a)) (F.C (F.e g)) τ σ (leftTransform (a+g) (A a) v s τ z)
      (rightTransform (a+g) (A g) w r σ z)

lemma pairEntry_lift (a g : K) (v w : Input) (s : X) (τ : L) (r : X) (σ : L)
    (x y p : V K m) (l : ι) :
    F.pairEntry A a g (F.liftSignal u a v) (F.liftSignal u g w) s τ r σ (x,y,p,l) =
      gram (F.G a s τ g r σ)
        (coords (clsFourier (a+g) (A a s τ) u (v s τ) x y p) l)
        (coords (clsFourier (a+g) (A g r σ) u (w r σ) y x p) l) := by
  rw [F.gram_pair, pairEntry]
  exact congrArg (_ * ·) (congrArg₂ (pairBlock (F.C (F.e a)) (F.C (F.e g)) τ σ)
    (funext (F.lift_fourier u (a+g) (A a s τ) a s (v s τ) x y p l))
    (funext (F.lift_fourier u (a+g) (A g r σ) g r (w r σ) y x p l)))

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.gram_pair
#print axioms ExplicitRIP.SignList.FrameData.lift_fourier
#print axioms ExplicitRIP.SignList.FrameData.pairEntry_lift

