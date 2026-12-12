import KernelAblationBase

/-! # Two shorter dependencies after replacing one of the factors -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList
open scoped Classical ComplexConjugate

namespace ExplicitRIP.Kernel
noncomputable section

variable {K S L J P Y ι : Type} {m k : ℕ}
  [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
  [Fintype S] [Fintype L] [Fintype J] [Fintype ι]

/-- The column and its scale may change with z. -/
def Shared (u : Free K m → ι → EuclideanSpace ℂ ι) (X : V K m) : Prop :=
  ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ z : V K m, ∃ (l : ι) (b : ℂ), ∀ i, u (X,z) l i * b = v i

variable (A : K → S → L → P → J → ℂ)
  (B : Y → Mtx K m) (c : K → S → L → V K m → Y)
  (u : Free K m → ι → EuclideanSpace ℂ ι)
  (Ψ : P × Atom K m ι → K × S × L × Atom K m ι × J → ℂ)
  (he : ∀ p a s τ x i, Ψ p (a,s,τ,x,i) =
    A a s τ p.1 i * modulated B c u a s τ p.2 x)
  (ha : NullAt (frameMatrix A) k)

include he ha

/-- Only positions (0,X,0,l) are used when all colors give the same matrix. -/
theorem fixed_color [DecidableEq ι] (B₀ : Mtx K m) (hb : ∀ a s τ X, B (c a s τ X) = B₀)
    (ho : ∀ y, Orthonormal ℂ (u y)) (r : ι) :
    NullAt Ψ (k * Fintype.card (V K m) * Fintype.card ι) := by
  let f : V K m × ι ↪ Atom K m ι := ⟨fun y ↦ ((0,y.1,0),y.2),by
    rintro ⟨x,l⟩ ⟨y,p⟩ h
    simpa using h⟩
  let w := fun y : V K m × ι ↦ conj (u (y.1,0) y.2 r)
  obtain ⟨l,hl⟩ := row_nonzero (u (0,0)) (ho _) r
  let D := fun i : FrameCol K S L J ↦ modulated B c u i.1 i.2.1 i.2.2.1
  rw [mul_assoc,← Fintype.card_prod]
  refine ha.tensor_on D (shuffle K S L J _) Ψ
    (fun p i x ↦ he p i.1 i.2.1 i.2.2.1 x i.2.2.2) f w ⟨(0,l),hl⟩
    (fun p ↦ fixedImage B₀ p.1 * (if p.2 = r then 1 else 0)) ?_
  intro i p
  have hc : B ∘ c i.1 i.2.1 i.2.2.1 = fun _ ↦ B₀ := funext (hb _ _ _)
  rw [Fintype.sum_prod_type,← middle_fixed i.1,sum_mul]
  refine sum_congr rfl fun X _ ↦ ?_
  change (∑ l, middle i.1 (B ∘ c i.1 i.2.1 i.2.2.1) p.1 (0,X,0) *
    u (X,0) l p.2 * conj (u (X,0) l r)) = _
  simp only [hc,mul_assoc,← mul_sum,row_orth _ (ho _)]

/-- For a shared direction, each pair (x₁,z) uses only its selected column. -/
theorem shared_column (X : V K m) (hs : Shared u X) :
    NullAt Ψ (k * Fintype.card (V K m)^2) := by
  obtain ⟨v,hv,h⟩ := hs
  choose l b hb using h
  have h0 : b 0 ≠ 0 := by
    intro hz
    apply hv
    funext i
    rw [← hb 0 i,hz,mul_zero]
    rfl
  let f : Free K m ↪ Atom K m ι := ⟨fun y ↦ ((y.1,X,y.2),l y.2),by
    intro x y h
    exact Prod.ext (congrArg (fun z ↦ z.1.1) h) (congrArg (fun z ↦ z.1.2.2) h)⟩
  let D := fun i : FrameCol K S L J ↦ modulated B c u i.1 i.2.1 i.2.2.1
  rw [sq,← Fintype.card_prod]
  refine ha.tensor_on D (shuffle K S L J _) Ψ
    (fun p i x ↦ he p i.1 i.2.1 i.2.2.1 x i.2.2.2) f (fun y ↦ b y.2) ⟨(0,0),h0⟩
    (fun p ↦ wave X p.1 * v p.2) ?_
  intro i p
  rw [Fintype.sum_prod_type,← middle_slice i.1 (B ∘ c i.1 i.2.1 i.2.2.1),sum_mul]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun z _ ↦ ?_
  change middle i.1 (B ∘ c i.1 i.2.1 i.2.2.1) p.1 (y,X,z) *
    u (X,z) (l z) p.2 * b z = _
  rw [mul_assoc,hb]

end
end ExplicitRIP.Kernel

#print axioms ExplicitRIP.Kernel.fixed_color
#print axioms ExplicitRIP.Kernel.shared_column
