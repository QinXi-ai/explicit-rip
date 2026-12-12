import SignTestCross
import SignTestNet

/-! # Reduction to the two projections of a mask

Each nonempty mask determines its two minimal supports. Padding assignments by
zero outside these supports keeps their squared norms bounded by one. Enlarging
either support only increases the cut-off, so no support multiplicity is needed.
-/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [DecidableEq I] [Fintype R] [DecidableEq R] [Fintype N]

def pad {P : Finset I} (u : ↥P → ↥(net R)) (i : I) : R → ℝ :=
  if hi : i ∈ P then (u ⟨i, hi⟩).val else fun _ ↦ 0

lemma pad_sq {P : Finset I} (u : ↥P → ↥(net R)) (i : I) : ∑ k, pad u i k ^ 2 ≤ 1 := by
  unfold pad
  split
  next h => exact net_sq (u ⟨i,h⟩).property
  next => simp

def MaskPass (ℓ : ℝ) (Z Y : N → I × R → ℝ) (M : Finset (I × I)) : Prop :=
  ∀ (u : ↥(M.image Prod.fst) → ↥(net R)) (v : ↥(M.image Prod.snd) → ↥(net R)),
    |cross Z Y M (pad u) (pad v)| ≤
      cutoff N R (M.image Prod.fst).card (M.image Prod.snd).card M.card ℓ

private lemma pad_cross (Z Y : N → I × R → ℝ) (M : Finset (I × I)) (u v : I → R → ℝ)
    (hu : ∀ i ∈ M.image Prod.fst, u i ∈ net R)
    (hv : ∀ j ∈ M.image Prod.snd, v j ∈ net R) :
    cross Z Y M u v = cross Z Y M
      (pad (P := M.image Prod.fst) (fun i ↦ ⟨u i.val, hu i.val i.property⟩))
      (pad (P := M.image Prod.snd) (fun j ↦ ⟨v j.val, hv j.val j.property⟩)) := by
  refine sum_congr rfl fun e he ↦ ?_
  simp [pad, mem_image_of_mem Prod.fst he, mem_image_of_mem Prod.snd he]

lemma crossTests_of_maskPass {Z Y : N → I × R → ℝ} {ℓ : ℝ}
    (h : ∀ M, MaskPass ℓ Z Y M) : CrossTests (net R) ℓ Z Y := by
  intro P S M hM u v hu hv
  have hP : M.image Prod.fst ⊆ P := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact (mem_product.mp (hM he)).1
  have hS : M.image Prod.snd ⊆ S := by
    intro j hj
    obtain ⟨e, he, rfl⟩ := mem_image.mp hj
    exact (mem_product.mp (hM he)).2
  rw [pad_cross Z Y M u v (fun i hi ↦ hu i (hP hi)) (fun j hj ↦ hv j (hS hj))]
  refine (h M _ _).trans ?_
  unfold cutoff cost
  gcongr

lemma maskPass_empty (ℓ : ℝ) (Z Y : N → I × R → ℝ) : MaskPass ℓ Z Y ∅ := by
  intro u v
  simp [cross, cutoff]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.crossTests_of_maskPass
