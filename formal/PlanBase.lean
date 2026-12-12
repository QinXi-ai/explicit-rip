import RipBudgetsContacts
import SignListPass
import ClassMissed

/-! # Common support, contacts, and the two tests on actual lines -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

abbrev ColorPair (j E : ℕ) := FirstColor j E × SecondColor j E
abbrev Supports (F ι : Type) (j E : ℕ) :=
  F → FirstSeed j → SecondSeed j → Finset (Atom F (m j E) ι)
abbrev Inputs (F ι : Type) (j E : ℕ) :=
  F → FirstSeed j → SecondSeed j → Signal F (m j E) ι (FrameIndex j)
abbrev List₁ (F : Type) (j E : ℕ) := F → FirstSeed j → SecondSeed j → F →
  V F (m j E) → V F (m j E) → Finset (FirstColor j E)
abbrev List₂ (F : Type) (j E : ℕ) := F → FirstSeed j → SecondSeed j → F →
  V F (m j E) → V F (m j E) → FirstColor j E → Finset (SecondColor j E)
abbrev Candidates (F : Type) (j E : ℕ) :=
  F → FirstSeed j → SecondSeed j → V F (m j E) → Finset (F × V F (m j E))
abbrev Slices (F : Type) (j E : ℕ) :=
  F → FirstSeed j → SecondSeed j → V F (m j E) → Finset (Plane F (m j E))

def targets (g : F) := univ.filter fun a ↦ d.frame.batch a ≠ d.frame.batch g
def firstColor := Frame.firstColor d.directions d.frequencies d.colors.Z₁
def contact := d.frame.contact d.colors.matrix d.label d.u

variable (I : Supports F ι j E)
variable (D₁ : List₁ F j E) (D₂ : List₂ F j E)
variable (a : F) (s : FirstSeed j) (τ : SecondSeed j) (g : F) (r : FirstSeed j) (σ : SecondSeed j)

def misses :=
  let D := d.contact a s τ g r σ
  D.edges fun i w ↦ D.heavyAt (T E) (I a s τ) (I g r σ) i w ∧
    ¬ (firstLine d.firstColor (D₁ g) a s r σ i w ∧
       secondLine d.firstColor d.colors.Z₂ (D₂ g) a s r σ τ i w)

def Small (I : Supports F ι j E) := ∀ g r σ, (I g r σ).card ≤ baseK E

structure GoodLists : Prop where
  coset : ∀ g r σ y, ∀ a ∈ d.targets g, OnCosets (d.batchSum (d.frame.batch a)) (D₁ g r σ a y)
  cap₁ : ∀ g r σ y, ∀ a ∈ d.targets g, ∀ p,
    ((D₁ g r σ a y p).card:ℝ) ≤ samplerCap (FirstColor j E)
  cap₂ : ∀ g r σ y, ∀ a ∈ d.targets g, ∀ p x,
    ((D₂ g r σ a y p x).card:ℝ) ≤ samplerCap (SecondColor j E)
  size : ∀ g r σ, ∀ a ∈ d.targets g, ∀ s τ i,
    ((d.misses I D₁ D₂ a s τ g r σ i).card : ℝ) ≤ slot E

structure Covers (C : Candidates F j E) (Spt : Slices F j E) : Prop where
  width : ∀ g r σ y, ((C g r σ y).card:ℝ) ≤ secondAtom j E * Fintype.card (V F (m j E))
  small : ∀ g r σ y, (Spt g r σ y).card * Fintype.card F ^ (2*b j) < R₀ j E ^ (2*b j)
  heavy : ∀ g r σ, ∀ a ∈ d.targets g, ∀ s τ i w,
    (d.contact a s τ g r σ).heavyAt (T E) (I a s τ) (I g r σ) i w →
      (a,w.2) ∈ C g r σ w.1
  inside : ∀ g r σ y a x, (a,intercept (a+g) x) ∈ C g r σ y → x ∈ Spt g r σ y

@[simp] theorem mem_targets : a ∈ d.targets g ↔ d.frame.batch a ≠ d.frame.batch g :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem targets_symm : a ∈ d.targets g ↔ g ∈ d.targets a := by
  simp only [mem_targets,ne_comm]

theorem sound_at (ha : a ∈ d.targets g) :
    Sound (d.contact a s τ g r σ) (T E : ℝ) :=
  d.frame.contact_sound _ _ _ (T_pos E) (d.admissible.V_size d.hF)
    d.colors.symmetric d.localBounds ((d.mem_targets a g).mp ha) s τ r σ

theorem contact_swap :
    (d.contact a s τ g r σ).rev = d.contact g r σ a s τ :=
  d.frame.contact_rev _ _ _ _ _ _ _ _ _

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.mem_targets
#print axioms ExplicitRIP.RipSize.Data.sound_at
#print axioms ExplicitRIP.RipSize.Data.contact_swap
