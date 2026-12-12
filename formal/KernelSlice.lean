import KernelFlat

/-! # A common sparse input for all the modulated right factors -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.Kernel
noncomputable section

variable {K ι : Type} {m : ℕ} [Field K] [Fintype K] [DecidableEq K]
  [Algebra (ZMod 2) K] [Fintype ι] [DecidableEq ι]

def wave (X : V K m) (v : Point K m) : ℂ :=
  normFactor K m ^ 3 * χ (X ⬝ᵥ v.2.1) *
    ((if v.1 = 0 then (Fintype.card (V K m) : ℂ) else 0) *
      (if v.2.2 = 0 then (Fintype.card (V K m) : ℂ) else 0))

/-- The characters in the first and third coordinates force both
physical coordinates to vanish. Every quadratic term then vanishes. -/
lemma middle_slice (a : K) (B : V K m → Mtx K m) (X : V K m) (v : Point K m) :
    ∑ y : V K m, ∑ z : V K m, middle a B v (y,X,z) = wave X v := by
  let g := a^2 * (v.1 ⬝ᵥ v.2.1) + (v.1 ⬝ᵥ (B X *ᵥ v.2.2)) + a * (v.2.1 ⬝ᵥ v.2.2)
  calc
    _ = normFactor K m ^ 3 * χ (X ⬝ᵥ v.2.1) * χ g *
        ((∑ y, χ (v.1 ⬝ᵥ y)) * ∑ z, χ (v.2.2 ⬝ᵥ z)) := by
      rw [sum_mul_sum,mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      change normFactor K m^3 * χ (g + (y ⬝ᵥ v.1) + (X ⬝ᵥ v.2.1) + (z ⬝ᵥ v.2.2)) = _
      rw [dotProduct_comm y v.1,dotProduct_comm z v.2.2,χ_add,χ_add,χ_add]
      ring
    _ = _ := by
      rw [sum_χ_dot,sum_χ_dot,wave]
      by_cases hx : v.1 = 0 <;> by_cases hz : v.2.2 = 0 <;> simp [hx,hz,g]

variable (X : V K m) (u : Free K m → ι → EuclideanSpace ℂ ι) (r t : ι)

/-- The coefficient vector is independent of the group, both seeds,
the frame index and the color map. -/
def sliceInput (x : Atom K m ι) : ℂ :=
  if x.1.2.1 = X then pairCoeff (u x.1.2) r t x.2 else 0

def sliceSet : Finset (Atom K m ι) := univ.filter fun x ↦ sliceInput X u r t x ≠ 0

def sliceImage (p : Atom K m ι) : ℂ :=
  wave X p.1 * ((if p.2 = r then 1 else 0) + (if p.2 = t then 1 else 0))

theorem slice_synth {Y S L : Type} (B : Y → Mtx K m) (c : K → S → L → V K m → Y)
    (ho : ∀ y, Orthonormal ℂ (u y)) (a : K) (s : S) (τ : L) (p : Atom K m ι) :
    ∑ x, modulated B c u a s τ p x * sliceInput X u r t x = sliceImage X r t p := by
  let b := (if p.2 = r then (1:ℂ) else 0) + (if p.2 = t then 1 else 0)
  have inner (x : Point K m) :
      ∑ l, modulated B c u a s τ p (x,l) * sliceInput X u r t (x,l) =
      if x.2.1 = X then middle a (B ∘ c a s τ) p.1 x * b else 0 := by
    by_cases h : x.2.1 = X
    · simp only [modulated,sliceInput,h,ite_true,mul_assoc,← mul_sum]
      rw [pair_synth _ _ _ (ho _)]
    · simp [sliceInput,h]
  rw [Fintype.sum_prod_type]
  simp_rw [inner]
  rw [sliceImage,← middle_slice a (B ∘ c a s τ),Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_prod_type,sum_comm,sum_mul]
  simp [b]

omit [Algebra (ZMod 2) K] [Field K] in
theorem slice_count (hrt : r ≠ t) (ho : ∀ y, Orthonormal ℂ (u y))
    {b : ℝ} (hb : 0 < b) (hf : ∀ y l i, u y l i = b ∨ u y l i = -(b:ℂ)) :
    2 * (sliceSet X u r t).card = Fintype.card (V K m)^2 * Fintype.card ι := by
  have inner (x : Point K m) :
      2 * (∑ l, if sliceInput X u r t (x,l) ≠ 0 then 1 else 0) =
      if x.2.1 = X then Fintype.card ι else 0 := by
    by_cases hx : x.2.1 = X
    · simp only [sliceInput,hx,ite_true]
      rw [← card_filter]
      exact pair_half _ _ _ hrt (ho _) hb (hf _)
    · simp [sliceInput,hx]
  rw [sliceSet,card_filter,Fintype.sum_prod_type,mul_sum]
  simp_rw [inner]
  have hh : (∑ y : V K m, ∑ _z : V K m, if y = X then Fintype.card ι else 0) =
      Fintype.card (V K m)*Fintype.card ι := by
    rw [sum_comm]
    simp
  simp only [Fintype.sum_prod_type,hh,sum_const,card_univ,smul_eq_mul,sq,mul_assoc]

end
end ExplicitRIP.Kernel

#print axioms ExplicitRIP.Kernel.middle_slice
#print axioms ExplicitRIP.Kernel.slice_synth
#print axioms ExplicitRIP.Kernel.slice_count
