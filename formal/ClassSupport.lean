import MissedMeetings
import LineListsBase

/-! # Counting point/modulation pairs per class -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.LineLists

/-- A class support counts one atom for all copies of the frame index. -/
abbrev Atom (K : Type) (m : ℕ) (ι : Type) := Point K m × ι
abbrev Signal (K : Type) (m : ℕ) (ι κ : Type) := Atom K m ι → κ → ℂ

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def active (I : Finset (Atom K m ι)) (v : Signal K m ι κ) :=
  ∀ x ∉ I, v x = 0

def atomEn (I : Finset (Atom K m ι)) (v : Signal K m ι κ) : ℝ :=
  ∑ x ∈ I, en (v x)

def signalEn (v : Signal K m ι κ) : ℝ := atomEn univ v

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι] in
lemma atomEn_nonneg (I : Finset (Atom K m ι)) (v : Signal K m ι κ) : 0 ≤ atomEn I v :=
  sum_nonneg fun _ _ ↦ en_nonneg _

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [DecidableEq ι] in
lemma atomEn_le (I : Finset (Atom K m ι)) (v : Signal K m ι κ) : atomEn I v ≤ signalEn v :=
  sum_le_univ_sum_of_nonneg fun _ ↦ en_nonneg _

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [DecidableEq ι] in
lemma active.energy {I : Finset (Atom K m ι)} {v : Signal K m ι κ} (h : active I v) :
    atomEn I v = signalEn v :=
  sum_subset (subset_univ _) fun x _ hx ↦ by rw [h x hx, en_zero]

def lineOf (t : K) (x : Point K m) : Lines K m := (x.2.1,x.1-t • x.2.2)

omit [Algebra (ZMod 2) K] [DecidableEq K] [Fintype K] in
@[simp] lemma lineOf_linePoint (t : K) (X p z : V K m) :
    lineOf t (linePoint t X p z) = (X,p) := by simp [lineOf,linePoint]

def lineCoeff (t : K) (v : Signal K m ι κ) (i : Lines K m) : LineInput K m ι κ :=
  fun k z l ↦ v (linePoint t i.1 i.2 z,l) k

def lineSupport (t : K) (I : Finset (Atom K m ι)) (i : Lines K m) (z : V K m) :=
  univ.filter fun l ↦ (linePoint t i.1 i.2 z,l) ∈ I

omit [Algebra (ZMod 2) K] [DecidableEq K] [DecidableEq ι] in
lemma sum_atoms {A : Type*} [AddCommMonoid A] (t : K) (f : Atom K m ι → A) :
    (∑ x, f x) = ∑ i : Lines K m, ∑ z, ∑ l, f (linePoint t i.1 i.2 z, l) := by
  rw [Fintype.sum_prod_type, sum_lines t, Fintype.sum_prod_type]

omit [Algebra (ZMod 2) K] [DecidableEq K] [DecidableEq ι] in
lemma signalEn_lines (t : K) (v : Signal K m ι κ) :
    ∑ i, inputEn (lineCoeff t v i) = signalEn v := by
  rw [signalEn, atomEn, sum_atoms t]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inputEn, sum_comm]
  exact sum_congr rfl fun z _ ↦ sum_comm

omit [Algebra (ZMod 2) K] [Fintype K] [Fintype κ] [DecidableEq K] [DecidableEq ι] in
lemma active.line {I : Finset (Atom K m ι)} {v : Signal K m ι κ} (h : active I v)
    (t : K) (i : Lines K m) (k : κ) (z : V K m) (l : ι) (hl : l ∉ lineSupport t I i z) :
    lineCoeff t v i k z l = 0 := by
  simp only [lineSupport, mem_filter, mem_univ, true_and] at hl
  simp only [lineCoeff, h _ hl, Pi.zero_apply]

omit [Algebra (ZMod 2) K] in
lemma countLine_sum (t : K) (I : Finset (Atom K m ι)) :
    ∑ i, countLine (lineSupport t I i) = (I.card:ℝ) := by
  have H := sum_atoms t (fun x : Atom K m ι ↦ if x ∈ I then (1:ℝ) else 0)
  simp only [countLine, lineSupport, natCast_card_filter]
  refine Eq.trans ?_ (H.symm.trans ?_)
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun z _ ↦ sum_congr rfl fun l _ ↦ ?_
    by_cases h : (linePoint t i.1 i.2 z,l) ∈ I <;> simp [h]
  rw [← sum_subset (subset_univ I) (fun x _ hx ↦
    show (if x ∈ I then (1:ℝ) else 0) = 0 by simp [hx])]
  exact (sum_congr rfl (fun x hx ↦ ite_eq_left hx)).trans (by simp)

def atomLabel (side : Bool) (t : K) (M : Mtx K m) (x : Atom K m ι) : V K m :=
  let i := lineOf t x.1
  if side then leftLabel t M i.1 i.2 else rightLabel t M i.1 i.2

/-- We can overestimate each color class by the whole support before
looking for heavy labels. This only increases the heavy family. -/
def largeLabels (t : K) (M : Mtx K m) (I J : Finset (Atom K m ι)) (cutoff : ℝ) :=
  heavyLabels I J (atomLabel true t M) (atomLabel false t M) cutoff

omit [DecidableEq ι] [Fintype ι] in
theorem largeLabels_size (t : K) (M : Mtx K m) {I J : Finset (Atom K m ι)} {k cutoff : ℝ}
    (hc : 0 < cutoff) (hi : (I.card:ℝ) ≤ k) (hj : (J.card:ℝ) ≤ k) :
    ((largeLabels t M I J cutoff).card:ℝ) ≤ 2*k/cutoff :=
  heavy_count I J _ _ hc hi hj

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.signalEn_lines
#print axioms ExplicitRIP.Geometry.countLine_sum
#print axioms ExplicitRIP.Geometry.largeLabels_size
