import SignListFormCommon

/-! # The three common-coordinate forms in the physical line notation -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Frame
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

lemma firstForm_filter (a g : K) (P : Coord K m ι → X → X → L → Prop) (v w : Output) :
    F.firstForm A a g P v w =
      F.maskedForm A a g (fun z s r ↦ univ.filter fun e ↦ P z s r e.2) v w := by
  simp only [firstForm, maskedForm, pairForm, sum_filter]
  congr 1
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦
    sum_congr rfl fun e _ ↦ ?_
  by_cases h : P z s r e.2
  · have he : mixedInput P (a+g) (A g) w s r e.2 z =
        rightTransform (a+g) (A g) w r e.2 z := funext fun _ ↦ ite_eq_left h
    rw [he, ite_eq_left h]
  · have he : mixedInput P (a+g) (A g) w s r e.2 z = 0 := funext fun _ ↦ ite_eq_right h
    rw [he, ite_eq_right h]
    simp [pairBlock,blockVector]

variable {Y : Type} (M : Y → Mtx K m) (c : K → X → L → V K m → Y)
variable [DecidableEq K] [DecidableEq ι] [CharP K 2]
local notation "Mat" => (fun a s τ ↦ M ∘ c a s τ)
local notation "Mask" => X → L → X → L → Lines K m → Lines K m → Prop
variable {Y₁ Y₂ : Type} [DecidableEq Y₁] [DecidableEq Y₂]
variable (c₁ : K → X → V K m → Y₁) (c₂ : L → V K m → Y₂)
variable (D₁ : K → X → L → K → V K m → V K m → Finset Y₁)
variable (D₂ : K → X → L → K → V K m → V K m → Y₁ → Finset Y₂)
variable {a g : K} {T₀ : ℝ}

theorem fullForm_eq_contacts (hs : ∀ s τ r σ, Sound (F.contact M c u a s τ g r σ) T₀)
    (v w : Input) :
    F.fullForm Mat a g (F.liftSignal u a v) (F.liftSignal u g w) =
      ∑ s, ∑ τ, ∑ r, ∑ σ, (F.contact M c u a s τ g r σ).full (v s τ) (w r σ) := by
  have h := F.maskedForm_eq_contacts u M c hs (fun _ _ _ _ _ _ ↦ True) v w
  rw [physicalMask_full] at h
  exact h

theorem firstForm_eq_contacts (hs : ∀ s τ r σ, Sound (F.contact M c u a s τ g r σ) T₀)
    (v w : Input) :
    F.firstForm Mat a g (firstPass (a+g) (Mat g) c₁ (D₁ g) a)
      (F.liftSignal u a v) (F.liftSignal u g w) =
      ∑ s, ∑ τ, ∑ r, ∑ σ, (F.contact M c u a s τ g r σ).form
        (firstLine c₁ (D₁ g) a s r σ) (v s τ) (w r σ) := by
  have h := F.maskedForm_eq_contacts u M c hs
    (fun s _ r σ ↦ firstLine c₁ (D₁ g) a s r σ) v w
  rw [physicalMask_first] at h
  rw [F.firstForm_filter]
  exact h

omit [DecidableEq Y₁] in
theorem jointForm_eq_contacts (hs : ∀ s τ r σ, Sound (F.contact M c u a s τ g r σ) T₀)
    (v w : Input) :
    F.maskedForm Mat a g
      (jointMask (secondPass (a+g) (Mat g) c₁ c₂ (D₂ g) a)
        (secondPass (g+a) (Mat a) c₁ c₂ (D₂ a) g))
      (F.liftSignal u a v) (F.liftSignal u g w) =
      ∑ s, ∑ τ, ∑ r, ∑ σ, (F.contact M c u a s τ g r σ).form
        (fun i j ↦ secondLine c₁ c₂ (D₂ g) a s r σ τ i j ∧
          secondLine c₁ c₂ (D₂ a) g r s τ σ j i) (v s τ) (w r σ) := by
  have h := F.maskedForm_eq_contacts u M c hs
    (fun s τ r σ i j ↦ secondLine c₁ c₂ (D₂ g) a s r σ τ i j ∧
      secondLine c₁ c₂ (D₂ a) g r s τ σ j i) v w
  rw [physicalMask_joint] at h
  rw [add_comm g a]
  exact h

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.fullForm_eq_contacts
#print axioms ExplicitRIP.SignList.FrameData.firstForm_eq_contacts
#print axioms ExplicitRIP.SignList.FrameData.jointForm_eq_contacts

