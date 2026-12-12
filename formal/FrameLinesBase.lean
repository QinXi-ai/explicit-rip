import FramePair
import CrossGeometryCommon
import RestrictedMarked

/-! # Common-coordinate signals, point restrictions and class masks -/

open Finset ExplicitRIP.Geometry
open scoped Classical

namespace ExplicitRIP.Frame
noncomputable section

abbrev Coord (K : Type) (m : ℕ) (ι : Type) := V K m × V K m × V K m × ι
abbrev Signal (K : Type) (m : ℕ) (S L ι R E : Type) := S → L → Point K m → ι → R → E

variable {K S L ι R E Y₁ Y₂ Ω : Type} {m : ℕ}

def swapCoord (z : Coord K m ι) : Coord K m ι := (z.2.1, z.1, z.2.2)

@[simp] lemma swapCoord_swap (z : Coord K m ι) : swapCoord (swapCoord z) = z := rfl

/-- Fix the source plane y and the two identity indices. -/
def planePart (f : Signal K m S L ι R E) (r : S) (σ : L) (y : V K m) (l : ι) (k : R)
    (x : Plane K m) : E := f r σ (x.1,y,x.2) l k

def signalCut [Zero E] (A : S → L → V K m → Plane K m → Prop)
    (f : Signal K m S L ι R E) : Signal K m S L ι R E :=
  fun r σ x l k ↦ if A r σ x.2.1 (x.1,x.2.2) then f r σ x l k else 0

def signalEnergy [Fintype K] [Fintype S] [Fintype L] [Fintype ι] [Fintype R] [Norm E]
    (f : Signal K m S L ι R E) : ℝ := ∑ r, ∑ σ, ∑ x, ∑ l, ∑ k, ‖f r σ x l k‖^2

def signalSupported [Zero E] (Spt : S → L → V K m → Finset (Plane K m))
    (f : Signal K m S L ι R E) : Prop :=
  ∀ r σ y l k x, x ∉ Spt r σ y → planePart f r σ y l k x = 0

def signalInSeed [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q : S → E →ₗ[ℂ] E) (f : Signal K m S L ι R E) : Prop :=
  ∀ r σ x l k, Q r (f r σ x l k) = f r σ x l k

variable [Field K] [DecidableEq K] [Fintype K]
variable {T : Finset K} {g : K} {U : K → Submodule K (V K m)} {b : ℕ} {u δ : ℝ}
variable {cost : S → L → V K m → K × V K m → ℝ}
variable {Spt : S → L → V K m → Finset (Plane K m)}

def ordinaryKeep (M : ∀ r σ y, Marks (Spt r σ y) T g U b u δ (cost r σ y))
    (C : S → L → V K m → Finset (K × V K m)) (a : K) (r : S) (σ : L) (y : V K m) :=
  ordinaryOn g (C r σ y) ((M r σ y).exc (C r σ y)) a

def mixedKeep (M : ∀ r σ y, Marks (Spt r σ y) T g U b u δ (cost r σ y))
    (C : S → L → V K m → Finset (K × V K m)) (a : K) (r : S) (σ : L) (y : V K m) :=
  unrecorded ((M r σ y).exc (C r σ y)) (M r σ y).recorded a

def firstColor (U : K → Submodule K (V K m)) (i : ∀ a, Freq (U a) ≃ Ω)
    (Z : S → Ω → Y₁) (a : K) (s : S) (X : V K m) := Z s (i a (resFreq (U a) X))

variable [Algebra (ZMod 2) K]

def rightIntercept (t : K) (B : S → L → V K m → Mtx K m)
    (r : S) (σ : L) (z : Coord K m ι) :=
  shift t (B r σ z.2.1) (z.1+z.2.1) z.2.2.1

def firstPass [DecidableEq Y₁] (t : K) (B : S → L → V K m → Mtx K m)
    (c₁ : K → S → V K m → Y₁) (D₁ : S → L → K → V K m → V K m → Finset Y₁)
    (a : K) (z : Coord K m ι) (s r : S) (σ : L) : Prop :=
  c₁ a s z.1 ∈ D₁ r σ a z.2.1 (rightIntercept t B r σ z)

def secondPass [DecidableEq Y₂] (t : K) (B : S → L → V K m → Mtx K m)
    (c₁ : K → S → V K m → Y₁) (c₂ : L → V K m → Y₂)
    (D₂ : S → L → K → V K m → V K m → Y₁ → Finset Y₂)
    (a : K) (z : Coord K m ι) (s r : S) (σ τ : L) : Prop :=
  c₂ τ z.1 ∈ D₂ r σ a z.2.1 (rightIntercept t B r σ z) (c₁ a s z.1)

/-- Count all second seeds that pass for some opposite first seed. -/
def secondDegree [DecidableEq Y₂] [Fintype S] [Fintype L] (t : K)
    (B : S → L → V K m → Mtx K m)
    (c₁ : K → S → V K m → Y₁) (c₂ : L → V K m → Y₂)
    (D₂ : S → L → K → V K m → V K m → Y₁ → Finset Y₂)
    (a : K) (z : Coord K m ι) (r : S) (σ : L) : ℝ :=
  Geometry.degree c₂ id (fun s X ↦ D₂ r σ a z.2.1
    (rightIntercept t B r σ z) (c₁ a s X)) z.1

/-- F tests the right line and G tests the left line with both coordinates reversed. -/
def jointMask [Fintype L] (F G : Coord K m ι → S → S → L → L → Prop)
    (z : Coord K m ι) (s r : S) : Finset (L × L) :=
  univ.filter fun e ↦ F z s r e.2 e.1 ∧ G (swapCoord z) r s e.1 e.2

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def rightTransform (t : K) (B : S → L → V K m → Mtx K m) (f : Signal K m S L ι R E)
    (r : S) (σ : L) (z : Coord K m ι) (k : R) : E :=
  common t (B r σ) (fun x ↦ f r σ x z.2.2.2 k) z.2.1 z.1 z.2.2.1

def leftTransform (t : K) (B : S → L → V K m → Mtx K m) (f : Signal K m S L ι R E)
    (s : S) (τ : L) (z : Coord K m ι) (k : R) : E :=
  rightTransform t B f s τ (swapCoord z) k

def mixedInput (F : Coord K m ι → S → S → L → Prop) (t : K)
    (B : S → L → V K m → Mtx K m) (f : Signal K m S L ι R E)
    (s r : S) (σ : L) (z : Coord K m ι) (k : R) : E :=
  if F z s r σ then rightTransform t B f r σ z k else 0

end
end ExplicitRIP.Frame
