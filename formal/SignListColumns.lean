import SignListFrameData
import SignListBatchSplit

/-! # Full columns and their ordered class and group pairings -/

open Finset Real ExplicitRIP.Assembly
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

lemma flat_product (Y Z : Type) [Fintype Y] [Fintype Z] {a b : ℂ}
    (ha : a = (↑(√(Fintype.card Y : ℝ)) : ℂ)⁻¹ ∨ a = -(↑(√(Fintype.card Y : ℝ)) : ℂ)⁻¹)
    (hb : b = (↑(√(Fintype.card Z : ℝ)) : ℂ)⁻¹ ∨ b = -(↑(√(Fintype.card Z : ℝ)) : ℂ)⁻¹) :
    a * b = (↑(√(Fintype.card (Y × Z) : ℝ)) : ℂ)⁻¹ ∨
    a * b = -(↑(√(Fintype.card (Y × Z) : ℝ)) : ℂ)⁻¹ := by
  rw [Fintype.card_prod, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp

namespace FrameData

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)
variable {Z : Type} [Fintype Z] (D : K → X → L → Z → Z → ℂ)
variable (f : K → X → L → Z → U × R → ℂ)

/-- Rows are auxiliary frame coordinates and common coordinates. Each
column is indexed by a class, a common atom and a frame input. -/
def columns (p : (H × T × N) × Z) (q : K × X × L × Z × U × R) : ℂ :=
  F.A q.1 q.2.1 q.2.2.1 p.1 q.2.2.2.2 * D q.1 q.2.1 q.2.2.1 p.2 q.2.2.2.1

theorem columns_flat [DecidableEq Z] {D : K → X → L → Z → Z → ℂ} (hd : ClassData D)
    (p : (H × T × N) × Z) (q : K × X × L × Z × U × R) :
    F.columns D p q = (↑(√(Fintype.card ((H × T × N) × Z) : ℝ)) : ℂ)⁻¹ ∨
    F.columns D p q = -(↑(√(Fintype.card ((H × T × N) × Z) : ℝ)) : ℂ)⁻¹ :=
  flat_product _ _ (F.flat _ _ _ _ _) (hd.flat _ _ _ _ _)

def classOutput (a : K) (s : X) (τ : L) (p : (H × T × N) × Z) : ℂ :=
  ∑ j, F.A a s τ p.1 j * classMap (D a s τ) (f a s τ) p.2 j

def groupOutput (a : K) (p : (H × T × N) × Z) : ℂ :=
  ∑ s, ∑ τ, F.classOutput D f a s τ p

def classPair (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L) : ℂ :=
  ∑ x, ∑ y, (∑ p, conj (D a s τ p x) * D g r σ p y) *
    gram (F.G a s τ g r σ) (f a s τ x) (f g r σ y)

def groupPair (a g : K) : ℂ :=
  ∑ s, ∑ τ, ∑ r, ∑ σ, F.classPair D f a s τ g r σ

def crossSum [Fintype K] [DecidableEq B] : ℂ :=
  ∑ g, ∑ a with F.batch a ≠ F.batch g, F.groupPair D f a g

theorem classOutput_pair (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L) :
    (∑ p, conj (F.classOutput D f a s τ p) * F.classOutput D f g r σ p) =
      F.classPair D f a s τ g r σ := by
  rw [Fintype.sum_prod_type_right]
  exact class_map_pair (F.A a s τ) (F.A g r σ) (D a s τ) (D g r σ) (f a s τ) (f g r σ)
    (F.G a s τ g r σ) (frame_gram_action F.b F.S F.C (F.e a) s τ (F.e g) r σ)

theorem groupOutput_pair (a g : K) :
    (∑ p, conj (F.groupOutput D f a p) * F.groupOutput D f g p) = F.groupPair D f a g := by
  unfold groupOutput groupPair
  rw [sum_pair_classes (F.classOutput D f a) (F.classOutput D f g)]
  simp_rw [F.classOutput_pair]

end FrameData
end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FrameData.columns_flat
#print axioms ExplicitRIP.SignList.FrameData.classOutput_pair
#print axioms ExplicitRIP.SignList.FrameData.groupOutput_pair

