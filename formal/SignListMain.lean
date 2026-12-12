import SignListFormTests

/-! # The six physical terms of a group pair in common coordinates -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Frame
open scoped Classical ComplexConjugate

namespace ExplicitRIP.SignList.FrameData
noncomputable section

private lemma sum_swap_classes {X L : Type} [Fintype X] [Fintype L] (P : X → L → X → L → ℂ) :
    (∑ r, ∑ σ, ∑ s, ∑ τ, P r σ s τ) = ∑ s, ∑ τ, ∑ r, ∑ σ, P r σ s τ := by
  simpa only [Fintype.sum_prod_type] using (sum_comm (s := univ) (t := univ)
    (f := fun p q : X × L ↦ P p.1 p.2 q.1 q.2))

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)
variable {ι : Type} {m : ℕ} [Fintype ι]
variable (u : Free K m → ι → EuclideanSpace ℂ ι)
local notation "Input" => X → L → Geometry.Signal K m ι (U × R)
local notation "Output" => Frame.Signal K m X L ι R (EuclideanSpace ℂ T)
variable [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable {Y : Type} (M : Y → Mtx K m) (c : K → X → L → V K m → Y)
variable [DecidableEq K] [DecidableEq ι] [CharP K 2]
local notation "Mat" => (fun a s τ ↦ M ∘ c a s τ)
local notation "Mask" => X → L → X → L → Lines K m → Lines K m → Prop

omit [CharP K 2] [DecidableEq K] [DecidableEq ι] in
lemma reverse_contacts (a g : K) (P : Mask) (v w : Input) :
    conj (∑ r, ∑ σ, ∑ s, ∑ τ, (F.contact M c u g r σ a s τ).form
      (P r σ s τ) (w r σ) (v s τ)) =
      ∑ s, ∑ τ, ∑ r, ∑ σ, (F.contact M c u a s τ g r σ).form
        (fun i j ↦ P r σ s τ j i) (v s τ) (w r σ) := by
  simp only [map_sum, ← form_reverse, F.contact_rev]
  exact sum_swap_classes _

variable {Y₁ Y₂ : Type} [DecidableEq Y₁] [DecidableEq Y₂]
variable (c₁ : K → X → V K m → Y₁) (c₂ : L → V K m → Y₂)
variable (D₁ : K → X → L → K → V K m → V K m → Finset Y₁)
variable (D₂ : K → X → L → K → V K m → V K m → Y₁ → Finset Y₂)
variable {a g : K} {T₀ : ℝ}

set_option maxHeartbeats 800000 in
/-- No estimates on individual class pairs are needed to move the sum
of the six physical terms to the common-coordinate group calculation. -/
theorem mainTerms_eq_contacts (hs : ∀ s τ r σ, Sound (F.contact M c u a s τ g r σ) T₀)
    (E J Z O : K → K → Input) :
    F.mainTerms Mat (fun a g ↦ F.liftSignal u a (E a g))
      (fun a g ↦ F.liftSignal u a (J a g)) (fun a g ↦ F.liftSignal u a (Z a g))
      (fun a g ↦ F.liftSignal u a (O a g))
      (fun g a ↦ firstPass (a+g) (Mat g) c₁ (D₁ g) a)
      (fun g a ↦ secondPass (a+g) (Mat g) c₁ c₂ (D₂ g) a) a g =
    ∑ s, ∑ τ, ∑ r, ∑ σ, (F.contact M c u a s τ g r σ).main
      (firstLine c₁ (D₁ g) a s r σ)
      (firstLine c₁ (D₁ a) g r s τ)
      (fun i j ↦ secondLine c₁ c₂ (D₂ g) a s r σ τ i j ∧
        secondLine c₁ c₂ (D₂ a) g r s τ σ j i)
      (E a g s τ) (J a g s τ) (Z a g s τ) (O a g s τ)
      (E g a r σ) (J g a r σ) (Z g a r σ) (O g a r σ) := by
  have hs' (r σ s τ) : Sound (F.contact M c u g r σ a s τ) T₀ := by
    rw [← F.contact_rev]
    exact (hs s τ r σ).rev
  simp only [mainTerms, F.fullForm_eq_contacts u M c hs, F.fullForm_eq_contacts u M c hs',
    F.firstForm_eq_contacts u M c c₁ D₁ hs, F.firstForm_eq_contacts u M c c₁ D₁ hs',
    F.jointForm_eq_contacts u M c c₁ c₂ D₂ hs, Contact.main, Contact.full,
    sum_add_distrib, F.reverse_contacts]

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.reverse_contacts
#print axioms ExplicitRIP.SignList.FrameData.mainTerms_eq_contacts

