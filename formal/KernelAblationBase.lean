import KernelTensor

/-! # Lifting a dependency from a prescribed set of coefficient positions -/

open Finset ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate Classical

namespace ExplicitRIP.Kernel
noncomputable section

theorem NullAt.tensor_on {M I Z N L : Type} [Fintype I] [Fintype Z] [Fintype N] [Fintype L]
    {k : ℕ} {B : M → I → ℂ} (h : NullAt B k)
    (D : I → Z → Z → ℂ) (e : I × Z ≃ N)
    (Ψ : M × Z → N → ℂ) (he : ∀ p i z, Ψ p (e (i,z)) = B p.1 i * D i p.2 z)
    (f : L ↪ Z) (w : L → ℂ) (hw : ∃ l, w l ≠ 0)
    (v : Z → ℂ) (hv : ∀ i p, ∑ l, D i p (f l) * w l = v p) :
    NullAt Ψ (k*Fintype.card L) := by
  let u := Function.extend f w (fun _ ↦ 0)
  have hu (l) : u (f l) = w l := f.injective.extend_apply _ _ _
  have hz (z) (h : z ∉ Set.range f) : u z = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨l,hl⟩ := hw
  have hs : ∀ z ∉ univ.map f, u z = 0 := fun z h ↦
    hz z fun ⟨i,hi⟩ ↦ h (mem_map.mpr ⟨i,mem_univ _,hi⟩)
  have ht : ∀ i p, ∑ z, D i p z * u z = v p := by
    intro i p
    refine Eq.trans (Fintype.sum_of_injective f f.injective
      (fun j ↦ D i p (f j) * w j) (fun z ↦ D i p z * u z) ?_ ?_).symm (hv i p)
    · intro z h
      rw [hz z h,mul_zero]
    · intro j
      rw [hu]
  simpa only [card_map,card_univ] using
    h.tensor D e Ψ he (univ.map f) u ⟨f l,by rwa [hu]⟩ hs v ht

variable {K ι : Type} {m : ℕ} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 2) K] [Fintype ι] [DecidableEq ι]

def fixedImage (B : Mtx K m) (v : Point K m) : ℂ :=
  normFactor K m ^ 3 * χ (v.1 ⬝ᵥ (B *ᵥ v.2.2)) *
    (if v.2.1 = 0 then (Fintype.card (V K m) : ℂ) else 0)

/-- With constant matrix B, summing only over X annihilates the middle
physical coordinate. The remaining phase no longer contains the group. -/
theorem middle_fixed (a : K) (B : Mtx K m) (v : Point K m) :
    ∑ X, middle a (fun _ ↦ B) v (0,X,0) = fixedImage B v := by
  let g := a^2 * (v.1 ⬝ᵥ v.2.1) + (v.1 ⬝ᵥ (B *ᵥ v.2.2)) + a * (v.2.1 ⬝ᵥ v.2.2)
  calc
    _ = normFactor K m ^ 3 * χ g * ∑ X, χ (v.2.1 ⬝ᵥ X) := by
      rw [mul_sum]
      refine sum_congr rfl fun X _ ↦ ?_
      change normFactor K m^3 * χ (g + ((0:V K m) ⬝ᵥ v.1) + (X ⬝ᵥ v.2.1) +
        ((0:V K m) ⬝ᵥ v.2.2)) = _
      rw [zero_dotProduct,add_zero,zero_dotProduct,add_zero,dotProduct_comm X v.2.1,χ_add,
        mul_assoc]
    _ = _ := by
      rw [sum_χ_dot,fixedImage]
      by_cases h : v.2.1 = 0 <;> simp [h,g]

lemma row_nonzero (u : ι → EuclideanSpace ℂ ι) (ho : Orthonormal ℂ u) (r : ι) :
    ∃ l, conj (u l r) ≠ 0 := by
  by_contra! h
  have hr := row_orth u ho r r
  simp [h] at hr

end
end ExplicitRIP.Kernel

#print axioms ExplicitRIP.Kernel.NullAt.tensor_on
#print axioms ExplicitRIP.Kernel.middle_fixed
