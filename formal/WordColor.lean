import WordSlope
import WordPencils

/-! # A bounded program for each entry of the actual color matrix

Both samplers use the same input vector. The short table sees just its
restricted frequency. The corresponding two pencil entries are added in
the scalar field, with their original deterministic field presentations.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.Geometry

namespace ExplicitRIP.Bounded

variable {I : Type} {x j E : I → ℕ} [∀ i, NeZero (j i)]

theorem PF.colorMatrix (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ q (E i)))
    {g : ∀ i, Scalar (j i)} {s : ∀ i, FirstSeed (j i)} {τ : ∀ i, SecondSeed (j i)}
    {v : ∀ i, V (Scalar (j i)) (m (j i) (E i))}
    {u w : ∀ i, Fin (m (j i) (E i))}
    (hg : PF x g) (hs : PT x (fun i ↦ (s i).val)) (hτ : PT x (fun i ↦ (τ i).val))
    (hv : PT x (fun i ↦ (vectorIndex _ _ (v i)).val))
    (hu : PT x (fun i ↦ (u i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PF x (fun i ↦ Algorithm.colorMatrix (a i) (g i) (s i) (τ i) (v i) (u i) (w i)) := by
  have hz₁ := PT.shortTable a hj hE hq hs (PT.restriction a hj hE hq hg hv)
  have hz₂ := PT.longTable a hj hE hq hτ (PT.longIndex a hv)
  have h₁ : PF x (fun i ↦ firstPencil _ _
      (shortTable _ _ (s i) (restriction (a i) (g i) (v i))) (u i) (w i)) :=
    PT.firstPencil a hj hE hq hz₁ hu hw
  have h₂ : PF x (fun i ↦ secondPencil _ _
      (longTable (a i) (τ i) (v i)) (u i) (w i)) :=
    PT.secondPencil a hj hE hq hz₂ hu hw
  exact h₁.add h₂ (Sampler.sizes a hj hE hq).2.2.2

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PF.colorMatrix
