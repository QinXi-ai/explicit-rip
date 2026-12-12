import CrossGeometryPointwise

/-! # Matching labels and the two changes to common line coordinates -/

open Finset
open scoped Matrix

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] {m : ℕ}

def rightLabel (t : K) (B : Mtx K m) (y r : V K m) : V K m :=
  r + t⁻¹ • (B *ᵥ y)

def leftLabel (t : K) (B : Mtx K m) (X p : V K m) : V K m :=
  p + e t B + t⁻¹ • (B *ᵥ X)

/-- For fixed d = X+y the two sides use only their own matrix. -/
def shift (t : K) (B : Mtx K m) (d p : V K m) : V K m :=
  p + e t B + t⁻¹ • (B *ᵥ d)

lemma label_swap (t : K) (B : Mtx K m) (X p : V K m) :
    leftLabel t B X p = rightLabel t B X p + e t B := by
  unfold leftLabel rightLabel
  ac_rfl

lemma shift_twice (t : K) (B : Mtx K m) (d p : V K m) :
    shift t B d (shift t B d p) = p := by
  unfold shift
  rw [add_assoc p, add_assoc p, add_assoc p, add_assoc (e t B + _),
    ZModModule.add_self, add_zero]

omit [Fintype K] in
lemma rightLabel_twice (t : K) (B : Mtx K m) (X p : V K m) :
    rightLabel t B X (rightLabel t B X p) = p := by
  rw [rightLabel, rightLabel, add_assoc, ZModModule.add_self, add_zero]

lemma leftLabel_twice (t : K) (B : Mtx K m) (X p : V K m) :
    leftLabel t B X (leftLabel t B X p) = p := shift_twice t B X p

def shiftEquiv (t : K) (B : Mtx K m) (d : V K m) : V K m ≃ V K m where
  toFun := shift t B d
  invFun := shift t B d
  left_inv := shift_twice t B d
  right_inv := shift_twice t B d

lemma label_match (t : K) (B : Mtx K m) (X y p r : V K m) :
    p+r = e t B + t⁻¹ • (B *ᵥ (X+y)) ↔
      leftLabel t B X p = rightLabel t B y r := by
  rw [← vec_add_zero, ← vec_add_zero (x := leftLabel t B X p), Matrix.mulVec_add, smul_add]
  unfold leftLabel rightLabel
  exact iff_of_eq (congrArg (fun u ↦ u = 0) (by ac_rfl))

lemma shift_match (t : K) (B D : Mtx K m) (d p r : V K m) :
    p+r = e t (B+D) + t⁻¹ • ((B+D) *ᵥ d) ↔
      shift t B d p = shift t D d r := by
  rw [← vec_add_zero, ← vec_add_zero (x := shift t B d p), Matrix.add_mulVec,
    smul_add, e_add]
  unfold shift
  exact iff_of_eq (congrArg (fun u ↦ u = 0) (by ac_rfl))

theorem cross_common [CharP K 2] [DecidableEq K] {a g t : K} (hag : a+g=t) (ht : t ≠ 0)
    {B D : V K m → Mtx K m} (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (X y p r z w : V K m) :
    cross a g B D (linePoint t X p z) (linePoint t y r w) =
      if shift t (B X) (X+y) p = shift t (D y) (X+y) r then
        χ (t⁻¹ * ((z+w) ⬝ᵥ (X+y))) / Fintype.card (V K m)
      else 0 := by
  simp only [cross_eq hag ht hB hD, shift_match]

/-- One matching pair of lines for each common label. -/
lemma sum_matching [DecidableEq K] {E : Type*} [AddCommMonoid E] (t : K)
    (B D : Mtx K m) (d : V K m) (F : V K m → V K m → E) :
    (∑ p, ∑ r, if shift t B d p = shift t D d r then F p r else 0) =
      ∑ p₀, F (shift t B d p₀) (shift t D d p₀) := by
  rw [← (shiftEquiv t B d).sum_comp]
  refine sum_congr rfl fun p₀ _ ↦ ?_
  rw [← (shiftEquiv t D d).sum_comp]
  simp [shiftEquiv, shift_twice]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.label_match
#print axioms ExplicitRIP.Geometry.cross_common
#print axioms ExplicitRIP.Geometry.sum_matching
