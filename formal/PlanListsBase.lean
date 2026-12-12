import PlanBase

/-! # Projection lists on all physical lines for one source class and direction -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

/-- For one source class and target group, the tag supplies the target
class and an arbitrary color pair for the source. -/
abbrev ListTag (j E : ℕ) := FirstSeed j × SecondSeed j × ColorPair j E

lemma card_listTag (j E : ℕ) : Fintype.card (ListTag j E) ≤ A j E := by
  simp only [ListTag, ColorPair, FirstSeed, SecondSeed, FirstColor, SecondColor,
    Fintype.card_prod, Fintype.card_fin, A, G, Z, sq]
  have hQ : 1 ≤ Q j := by unfold Q; exact Nat.pow_pos (batch_pos j)
  have hZ : 1 ≤ H₁ j E * H₂ j E := Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  rw [← mul_assoc (K j), mul_assoc (Q j)]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hQ) (Nat.le_mul_of_pos_left _ hZ)

variable (I : Supports F ι j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F)

def listHeavy (i : ListTag j E) (x : FirstColor j E) (y : SecondColor j E) :=
  largeLabels (a+g) (d.colors.matrix (x,y) + d.colors.matrix i.2.2)
    (I a i.1 i.2.1) (I g r σ) (localCutoff (T E))

def listShift (y : V F (m j E)) : V F (m j E) :=
  (a+g)⁻¹ • (d.colors.matrix (d.label g r σ y) *ᵥ y)

def ListValid (J₁ : Lines F (m j E) → Finset (FirstColor j E))
    (J₂ : Lines F (m j E) → FirstColor j E → Finset (SecondColor j E)) : Prop :=
  Valid (d.batchSum (d.frame.batch a)).toAddSubgroup univ (fun _ ↦ univ)
    (d.listHeavy I g r σ a) (d.listShift g r σ a)
    (fun x y ↦ (a+g)⁻¹ • (d.colors.P₁.M x *ᵥ y))
    (fun x y ↦ (a+g)⁻¹ • (d.colors.P₂.M x *ᵥ y))
    (pop E) (samplerCap (FirstColor j E)) (samplerCap (SecondColor j E)) J₁ J₂

theorem listValid_exists (hI : Small I) (ha : a ∈ d.targets g) :
    ∃ J₁ J₂, d.ListValid I g r σ a J₁ J₂ := by
  have ht : a+g ≠ 0 := by
    rw [← ZModModule.sub_eq_add, sub_ne_zero]
    exact fun h ↦ (d.mem_targets a g).mp ha (congrArg d.frame.batch h)
  refine d.lists (card_listTag j E) (d.frame.batch a) ht univ (fun _ ↦ univ)
    (d.listHeavy I g r σ a) (d.listShift g r σ a) ?_
  exact fun i x y ↦ heavy_card _ _ _ _ (hI a i.1 i.2.1) (hI g r σ) rfl

/-- The shift uses the actual right color. Moving the two target colors
to the pencil terms leaves exactly the original right label. -/
lemma list_label (x : FirstColor j E) (y : SecondColor j E) (w : Lines F (m j E)) :
    LineLists.label (d.listShift g r σ a)
      (fun x z ↦ (a+g)⁻¹ • (d.colors.P₁.M x *ᵥ z))
      (fun y z ↦ (a+g)⁻¹ • (d.colors.P₂.M y *ᵥ z)) x y w =
    rightLabel (a+g) (d.colors.matrix (x,y) + d.colors.matrix (d.label g r σ w.1))
      w.1 w.2 := by
  simp only [LineLists.label, listShift, rightLabel, Colors.matrix, Matrix.add_mulVec, smul_add]
  abel

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.listValid_exists
#print axioms ExplicitRIP.RipSize.Data.list_label
