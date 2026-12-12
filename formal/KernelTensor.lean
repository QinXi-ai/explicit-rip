import KernelBase
import KernelSlice

/-! # A common kernel construction for every frame and every choice of colors -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList
open scoped Classical

namespace ExplicitRIP.Kernel
noncomputable section

abbrev FrameCol (K S L J : Type) := K × S × L × J

def shuffle (K S L J Z : Type) :
    FrameCol K S L J × Z ≃ K × S × L × Z × J where
  toFun x := (x.1.1,x.1.2.1,x.1.2.2.1,x.2,x.1.2.2.2)
  invFun x := ((x.1,x.2.1,x.2.2.1,x.2.2.2.2),x.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable {K S L J P Y ι : Type} {m k : ℕ}
  [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod 2) K]
  [Fintype S] [Fintype L] [Fintype J] [Fintype ι] [DecidableEq ι]

def frameMatrix (A : K → S → L → P → J → ℂ) (p : P) (i : FrameCol K S L J) : ℂ :=
  A i.1 i.2.1 i.2.2.1 p i.2.2.2

/-- Given any frame dependency of length k, each column used in the
dependency contributes exactly q²T/2 available coefficient locations. -/
theorem lift_dependency (A : K → S → L → P → J → ℂ)
    (B : Y → Mtx K m) (c : K → S → L → V K m → Y)
    (u : Free K m → ι → EuclideanSpace ℂ ι)
    (Ψ : P × Atom K m ι → K × S × L × Atom K m ι × J → ℂ)
    (he : ∀ p a s τ x i, Ψ p (a,s,τ,x,i) =
      A a s τ p.1 i * modulated B c u a s τ p.2 x)
    (ha : NullAt (frameMatrix A) k)
    (ho : ∀ y, Orthonormal ℂ (u y)) {b : ℝ} (hb : 0 < b)
    (hf : ∀ y l i, u y l i = b ∨ u y l i = -(b:ℂ))
    (X : V K m) {r t : ι} (hrt : r ≠ t) :
    NullAt Ψ (k * Fintype.card (V K m)^2 * Fintype.card ι / 2) := by
  let D := fun i : FrameCol K S L J ↦ modulated B c u i.1 i.2.1 i.2.2.1
  let W := sliceSet X u r t
  let w := sliceInput X u r t
  have hc : 2 * W.card = Fintype.card (V K m)^2 * Fintype.card ι :=
    slice_count X u r t hrt ho hb hf
  have hι := Fintype.one_lt_card_iff.mpr ⟨r,t,hrt⟩
  have hp : 0 < Fintype.card (V K m)^2 * Fintype.card ι := by
    have : 0 < Fintype.card ι := zero_lt_one.trans hι
    positivity
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
  have hw : ∃ z, w z ≠ 0 := ⟨z,(mem_filter.mp hz).2⟩
  have hs : ∀ z ∉ W, w z = 0 := fun y hy ↦ by_contra fun hne ↦
    hy (mem_filter.mpr ⟨mem_univ _,hne⟩)
  have hk : k * Fintype.card (V K m)^2 * Fintype.card ι / 2 = k * W.card := by
    rw [Nat.mul_assoc,← hc,← Nat.mul_assoc,mul_comm k 2,Nat.mul_assoc,Nat.mul_div_right _ (by decide)]
  rw [hk]
  exact ha.tensor D (shuffle K S L J _) Ψ
    (fun p i x ↦ he p i.1 i.2.1 i.2.2.1 x i.2.2.2) W w hw hs (sliceImage X r t)
    (fun i p ↦ slice_synth X u r t B c ho i.1 i.2.1 i.2.2.1 p)

theorem structural [Fintype P] (A : K → S → L → P → J → ℂ)
    (B : Y → Mtx K m) (c : K → S → L → V K m → Y)
    (u : Free K m → ι → EuclideanSpace ℂ ι)
    (Ψ : P × Atom K m ι → K × S × L × Atom K m ι × J → ℂ)
    (he : ∀ p a s τ x i, Ψ p (a,s,τ,x,i) =
      A a s τ p.1 i * modulated B c u a s τ p.2 x)
    (hA : Fintype.card P < Fintype.card (FrameCol K S L J))
    (hι : 1 < Fintype.card ι) (ho : ∀ y, Orthonormal ℂ (u y))
    {b : ℝ} (hb : 0 < b) (hf : ∀ y l i, u y l i = b ∨ u y l i = -(b:ℂ)) :
    NullAt Ψ ((Fintype.card P+1) * Fintype.card (V K m)^2 * Fintype.card ι / 2) := by
  obtain ⟨r,t,hrt⟩ := Fintype.one_lt_card_iff.mp hι
  exact lift_dependency A B c u Ψ he (dependency _ hA) ho hb hf 0 hrt

end
end ExplicitRIP.Kernel

#print axioms ExplicitRIP.Kernel.lift_dependency
#print axioms ExplicitRIP.Kernel.structural
