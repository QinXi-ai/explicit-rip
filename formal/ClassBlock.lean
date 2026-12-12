import ClassSupport
import AssemblyTensor

/-! # Individual matched rectangles of actual point and modulation pairs -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.LineLists

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {M : Mtx K m} {l : V K m}

def projectAtom (x : Atom K m ι) : Free K m × ι := (x.1.2, x.2)

def recoverAtom (side : Bool) (t : K) (M : Mtx K m) (l : V K m) (x : Free K m × ι) :
    Atom K m ι := (if side then leftPoint t M l x.1 else rightPoint t M l x.1, x.2)

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] in
lemma recover_atom {side : Bool} {x : Atom K m ι} (h : atomLabel side t M x = l) :
    recoverAtom side t M l (projectAtom x) = x := by
  subst l
  rcases x with ⟨⟨v,X,z⟩,i⟩
  cases side <;>
    simp [recoverAtom,projectAtom,atomLabel,lineOf,leftPoint,rightPoint,
      leftLabel_twice,rightLabel_twice,linePoint]

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] in
lemma project_inj {side : Bool} {A : Finset (Atom K m ι)}
    (hA : ∀ x ∈ A, atomLabel side t M x = l) :
    Set.InjOn projectAtom (A : Set (Atom K m ι)) := by
  intro x hx y hy he
  exact (recover_atom (hA x hx)).symm.trans
    ((congrArg _ he).trans (recover_atom (hA y hy)))

def projectEquiv {side : Bool} {A : Finset (Atom K m ι)}
    (hA : ∀ x ∈ A, atomLabel side t M x = l) : A ≃ (A.image projectAtom) where
  toFun x := ⟨projectAtom x.val,mem_image_of_mem _ x.property⟩
  invFun y := ⟨recoverAtom side t M l y.val, by
    obtain ⟨x,hx,he⟩ := mem_image.mp y.property
    rw [← he,recover_atom (hA x hx)]
    exact hx⟩
  left_inv x := Subtype.ext (recover_atom (hA _ x.property))
  right_inv y := by
    apply Subtype.ext
    change projectAtom (recoverAtom side t M l y.val) = y.val
    obtain ⟨x,hx,he⟩ := mem_image.mp y.property
    rw [← he,recover_atom (hA x hx)]

def entries (a g : K) (B D : V K m → Mtx K m)
    (u : Free K m → ι → EuclideanSpace ℂ ι) (x y : Atom K m ι) :=
  cross a g B D x.1 y.1 * inner ℂ (u x.1.2 x.2) (u y.1.2 y.2)

variable [CharP K 2] {a g : K} {B D : V K m → Mtx K m}
variable {u : Free K m → ι → EuclideanSpace ℂ ι}
variable {A F : Finset (Atom K m ι)}

set_option maxHeartbeats 600000 in
theorem atom_rect (hag : a+g=t) (ht : t ≠ 0)
    (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (hm : ∀ x ∈ A, ∀ y ∈ F, B x.1.2.1 + D y.1.2.1 = M)
    (hA : ∀ x ∈ A, atomLabel true t M x = l)
    (hF : ∀ y ∈ F, atomLabel false t M y = l) {T : ℝ} (hu : Walsh.LocalBounds T u)
    (ha : (A.card:ℝ) ≤ T^3200 * T^((80:ℝ)/100))
    (hf : (F.card:ℝ) ≤ T^3200 * T^((80:ℝ)/100)) :
    RectBound (entries a g B D u) A F (T^(-(8:ℝ)/1000)) := by
  let p := projectEquiv hA
  let r := projectEquiv hF
  let H := matchedBlock a g t B D M l u (A.image projectAtom) (F.image projectAtom)
  refine rect_of_equiv p r H ?_ ?_
  · intro v y
    change (∑ z : (A.image projectAtom),
      (cross a g B D (leftPoint t M l z.val.1) (rightPoint t M l (r y).val.1) *
        inner ℂ (u z.val.1 z.val.2) (u (r y).val.1 (r y).val.2)) * v z) = _
    rw [← p.sum_comp]
    refine sum_congr rfl fun x _ ↦ ?_
    have hx : leftPoint t M l (p x).val.1 = x.val.1 :=
      congrArg Prod.fst (recover_atom (hA _ x.property))
    have hy : rightPoint t M l (r y).val.1 = y.val.1 :=
      congrArg Prod.fst (recover_atom (hF _ y.property))
    rw [hx,hy]
    rfl
  · refine matchedBlock_small hag ht hB hD ?_ l hu ?_ ?_
    · intro x y
      obtain ⟨x,rfl⟩ := p.surjective x
      obtain ⟨y,rfl⟩ := r.surjective y
      exact hm _ x.property _ y.property
    · exact (Nat.cast_le.mpr card_image_le).trans ha
    · exact (Nat.cast_le.mpr card_image_le).trans hf

theorem small_rectangle (hag : a+g=t) (ht : t ≠ 0)
    (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (hm : ∀ x ∈ A, ∀ y ∈ F, B x.1.2.1 + D y.1.2.1 = M)
    (hA : ∀ x ∈ A, atomLabel true t M x = l)
    (hF : ∀ y ∈ F, atomLabel false t M y = l) {T : ℝ} (hT : 0 < T)
    (hu : Walsh.LocalBounds T u) {I J : Finset (Atom K m ι)}
    (hai : A ⊆ I) (hfj : F ⊆ J)
    (hlight : l ∉ largeLabels t M I J (T^3200 * T^((80:ℝ)/100)))
    {G : κ → κ → ℂ} (hG : GramBound G) (f g' : Signal K m ι κ) :
    ‖tensorForm (entries a g B D u) A F G f g'‖ ≤
      (4 * T^(-(8:ℝ)/1000)) * Real.sqrt (atomEn A f) * Real.sqrt (atomEn F g') := by
  rw [largeLabels, mem_heavyLabels (by positivity)] at hlight
  have h₁ := not_or.mp hlight
  apply tensor_bound (by positivity) _ hG
  refine atom_rect hag ht hB hD hm hA hF hu ?_ ?_
  · refine (Nat.cast_le.mpr (card_le_card ?_)).trans (le_of_not_gt h₁.1)
    exact fun x hx ↦ mem_filter.mpr ⟨hai hx,hA x hx⟩
  · refine (Nat.cast_le.mpr (card_le_card ?_)).trans (le_of_not_gt h₁.2)
    exact fun y hy ↦ mem_filter.mpr ⟨hfj hy,hF y hy⟩

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.atom_rect
#print axioms ExplicitRIP.Geometry.small_rectangle
