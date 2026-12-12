import ClassMaskBounds
import ClassMissed

/-! # Heavy terms and permitted changes to line masks -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
variable {m : ℕ}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {D : Contact K m ι κ Y} {T : ℝ} {I J : Finset (Atom K m ι)}
variable {N : Lines K m → Lines K m → Prop} {f g : Signal K m ι κ}

def Contact.big (D : Contact K m ι κ Y) (T : ℝ) (I J : Finset (Atom K m ι))
    (N : Lines K m → Lines K m → Prop) (f g : Signal K m ι κ) :=
  D.form (fun i r ↦ D.heavyAt T I J i r ∧ N i r) f g

def Contact.rect (D : Contact K m ι κ Y) (N : Lines K m → Lines K m → Prop) :=
  MaskRect (fun i : Lines K m ↦ D.c i.1) (fun r : Lines K m ↦ D.d r.1) N

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [CharP K 2]
    [DecidableEq ι] [Fintype κ] [Fintype Y] [DecidableEq Y] in
lemma rect_all (D : Contact K m ι κ Y) : D.rect (fun _ _ ↦ True) :=
  fun _ _ ↦ ⟨fun _ ↦ True,fun _ ↦ True,fun _ _ _ _ ↦ by simp⟩

omit [CharP K 2] [DecidableEq ι] [Fintype Y] [DecidableEq Y] in
lemma form_split (D : Contact K m ι κ Y) (T : ℝ) (I J : Finset (Atom K m ι))
    (N : Lines K m → Lines K m → Prop) (f g : Signal K m ι κ) :
    D.form N f g = D.light T I J N f g + D.big T I J N f g := by
  simp only [Contact.light,Contact.big,Contact.form,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : D.heavyAt T I J (lineOf D.t x.1) (lineOf D.t y.1) <;> simp [h]

omit [CharP K 2] [DecidableEq ι] [Fintype Y] [DecidableEq Y] in
lemma big_diff (D : Contact K m ι κ Y) (T : ℝ) (I J : Finset (Atom K m ι))
    (N M : Lines K m → Lines K m → Prop) (f g : Signal K m ι κ) :
    D.big T I J N f g - D.big T I J (fun i r ↦ N i r ∧ M i r) f g =
    D.form (fun i r ↦ D.heavyAt T I J i r ∧ N i r ∧ ¬ M i r) f g := by
  simp only [Contact.big,Contact.form,← sum_sub_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases h : M (lineOf D.t x.1) (lineOf D.t y.1) <;> simp [h]
  split_ifs <;> simp_all only [sub_self]

lemma ite_instances (p : Prop) (a b : Decidable p) (x : ℂ) :
    @ite ℂ p a x 0 = @ite ℂ p b x 0 := by rw [Subsingleton.elim a b]

omit [Fintype Y] [DecidableEq Y] in
lemma big_rev (h : Sound D T) (I J : Finset (Atom K m ι))
    (N : Lines K m → Lines K m → Prop) (f g : Signal K m ι κ) :
    D.rev.big T J I (fun r i ↦ N i r) g f = conj (D.big T I J N f g) := by
  rw [Contact.big,Contact.big,← form_reverse]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hl : D.rev.linked (lineOf D.t x.1) (lineOf D.t y.1)
  · have h' := heavy_swap (I:=J) (J:=I) (B:=D.B) (c:=D.d) (d:=D.c) (t:=D.t)
      (i:=lineOf D.t x.1) (r:=lineOf D.t y.1) h.hT.le hl
    simp only [Contact.heavyAt,Contact.rev,h']
    exact ite_instances _ _ _ _
  · rw [term_off h.rev hl,ite_self,ite_self]

omit [Fintype Y] [DecidableEq Y] in
lemma big_unchanged (h : Sound D T) {f' g' : Signal K m ι κ}
    (hp : ∀ x y : Atom K m ι, D.linked (lineOf D.t x.1) (lineOf D.t y.1) →
      D.heavyAt T I J (lineOf D.t x.1) (lineOf D.t y.1) →
        f x = f' x ∧ g y = g' y) :
    D.big T I J N f g = D.big T I J N f' g' := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  by_cases hl : D.linked (lineOf D.t x.1) (lineOf D.t y.1)
  · by_cases hb : D.heavyAt T I J (lineOf D.t x.1) (lineOf D.t y.1)
    · obtain ⟨hf,hg⟩ := hp x y hl hb
      simp only [Contact.term,oneTerm,hf,hg]
    · simp [hb]
  · rw [term_off h hl,term_off h hl]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.form_split
#print axioms ExplicitRIP.Geometry.big_diff
#print axioms ExplicitRIP.Geometry.big_rev
#print axioms ExplicitRIP.Geometry.big_unchanged
