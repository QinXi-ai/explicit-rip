import ClassContact

/-! # Restrictions of all modulation and frame indices at a physical point -/

open Finset
open scoped Classical

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} {m : ℕ} {ι κ : Type}
variable {I : Finset (Atom K m ι)} {f : Signal K m ι κ}

def keep (A : V K m → Plane K m → Prop) (f : Signal K m ι κ) : Signal K m ι κ :=
  fun x ↦ if A x.1.2.1 (x.1.1,x.1.2.2) then f x else 0

lemma active.keep (h : active I f) (A : V K m → Plane K m → Prop) :
    active I (Geometry.keep A f) := by
  intro x hx
  simp only [Geometry.keep,h x hx,ite_self]

lemma keep_split (A : V K m → Plane K m → Prop) (f : Signal K m ι κ) :
    keep A f + keep (fun y x ↦ ¬ A y x) f = f := by
  funext x
  by_cases h : A x.1.2.1 (x.1.1,x.1.2.2) <;> simp [keep, h]

lemma keep_keep (A B : V K m → Plane K m → Prop) (f : Signal K m ι κ) :
    keep A (keep B f) = keep (fun y x ↦ A y x ∧ B y x) f := by
  funext x
  by_cases h : A x.1.2.1 (x.1.1,x.1.2.2) <;> simp [keep, h]

def supported (S : V K m → Finset (Plane K m)) (f : Signal K m ι κ) : Prop :=
  ∀ x : Atom K m ι, (x.1.1,x.1.2.2) ∉ S x.1.2.1 → f x = 0

lemma supported.keep {S : V K m → Finset (Plane K m)} (h : supported S f)
    (A : V K m → Plane K m → Prop) : supported S (Geometry.keep A f) := by
  intro x hx
  simp only [Geometry.keep,h x hx,ite_self]

lemma supported_mem (S : V K m → Finset (Plane K m)) (f : Signal K m ι κ) :
    supported S (keep (fun y x ↦ x ∈ S y) f) := by
  intro x hx
  simp [keep, hx]

variable [Fintype K] [Fintype ι] [Fintype κ]

lemma signalEn_nonneg (f : Signal K m ι κ) : 0 ≤ signalEn f := atomEn_nonneg _ f

lemma keep_le (A : V K m → Plane K m → Prop) (f : Signal K m ι κ) :
    signalEn (keep A f) ≤ signalEn f := by
  refine sum_le_sum fun x _ ↦ ?_
  by_cases h : A x.1.2.1 (x.1.1,x.1.2.2)
  · simp [keep,h]
  · simpa only [keep,h, ↓reduceIte,en_zero] using en_nonneg (f x)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.active.keep
#print axioms ExplicitRIP.Geometry.keep_split
#print axioms ExplicitRIP.Geometry.supported_mem
#print axioms ExplicitRIP.Geometry.keep_le
