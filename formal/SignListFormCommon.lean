import SignListLiftFourier

/-! # Exact reformulation for arbitrary predicates on the two lines -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Frame ExplicitRIP.Assembly
open scoped Classical ComplexConjugate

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
variable [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (A : K → X → L → V K m → Mtx K m)

lemma maskedForm_expand (a g : K) (v w : Output)
    (P : X → L → X → L → Lines K m → Lines K m → Prop) :
    F.maskedForm A a g (physicalMask (a+g) (A a) (A g) P) v w =
      ∑ s, ∑ τ, ∑ r, ∑ σ, ∑ z : Coord K m ι,
        if P s τ r σ (physicalLine (a+g) (A a) s τ (swapCoord z)) (physicalLine (a+g) (A g) r σ z)
        then F.pairEntry A a g v w s τ r σ z else 0 := by
  simp only [maskedForm, pairForm, physicalMask, sum_filter, Fintype.sum_prod_type (α₁:=L) (α₂:=L),
    mul_sum, mul_ite, mul_zero, pairEntry]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

variable {Y : Type} (M : Y → Mtx K m) (c : K → X → L → V K m → Y)
variable [DecidableEq K] [DecidableEq ι] [CharP K 2]
local notation "Mat" => (fun a s τ ↦ M ∘ c a s τ)
local notation "Mask" => X → L → X → L → Lines K m → Lines K m → Prop

theorem contact_form_common {a g : K} {s r : X} {τ σ : L} {T₀ : ℝ}
    (h : Sound (F.contact M c u a s τ g r σ) T₀)
    (P : Lines K m → Lines K m → Prop) (v w : Input) :
    (F.contact M c u a s τ g r σ).form P (v s τ) (w r σ) =
      ∑ z : Coord K m ι,
        if P (physicalLine (a+g) (Mat a) s τ (swapCoord z)) (physicalLine (a+g) (Mat g) r σ z)
        then F.pairEntry Mat a g (F.liftSignal u a v) (F.liftSignal u g w) s τ r σ z else 0 := by
  rw [form_common h]
  simp only [contact, joined_gram, mul_sum, allowance_mul, Coord, Fintype.sum_prod_type,
    physicalLine, swapCoord, rightIntercept, Function.comp_apply, F.pairEntry_lift]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [add_comm y x]

theorem maskedForm_eq_contacts {a g : K} {T₀ : ℝ}
    (hs : ∀ s τ r σ, Sound (F.contact M c u a s τ g r σ) T₀)
    (P : Mask) (v w : Input) :
    F.maskedForm Mat a g (physicalMask (a+g) (Mat a) (Mat g) P)
      (F.liftSignal u a v) (F.liftSignal u g w) =
      ∑ s, ∑ τ, ∑ r, ∑ σ, (F.contact M c u a s τ g r σ).form (P s τ r σ) (v s τ) (w r σ) := by
  rw [F.maskedForm_expand]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun τ _ ↦ sum_congr rfl fun r _ ↦
    sum_congr rfl fun σ _ ↦ (F.contact_form_common u M c (hs s τ r σ) _ v w).symm

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.contact_form_common
#print axioms ExplicitRIP.SignList.FrameData.maskedForm_eq_contacts

