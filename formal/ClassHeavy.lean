import ClassLight

/-! # The symmetric heavy relation on pairs of physical lines -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.LineLists

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {Y : Type} [DecidableEq Y] [Fintype Y]
variable {B : Y → Mtx K m} {c d : V K m → Y}
variable {I J : Finset (Atom K m ι)}

def combined (B : Y → Mtx K m) (c d : V K m → Y) (i r : Lines K m) :=
  B (c i.1) + B (d r.1)

def heavy (T : ℝ) (t : K) (B : Y → Mtx K m) (c d : V K m → Y)
    (I J : Finset (Atom K m ι)) (i r : Lines K m) : Prop :=
  rightLabel t (combined B c d i r) r.1 r.2 ∈
    largeLabels t (combined B c d i r) I J (localCutoff T)

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] in
lemma meet_label (t : K) (B : Y → Mtx K m) (c d : V K m → Y) (i r : Lines K m) :
    meet t (B ∘ c) (B ∘ d) i r ↔
      leftLabel t (combined B c d i r) i.1 i.2 =
        rightLabel t (combined B c d i r) r.1 r.2 := by
  rw [meet, ← shift_match, label_match]
  rfl

omit [DecidableEq K] in
lemma meet_swap {B D : V K m → Mtx K m} {i r : Lines K m} :
    meet t B D i r ↔ meet t D B r i := by
  rw [meet, meet, add_comm r.1, eq_comm]

omit [DecidableEq K] [Fintype ι] [DecidableEq ι] in
lemma atomLabel_swap (t : K) (M : Mtx K m) (x : Atom K m ι) :
    atomLabel true t M x = atomLabel false t M x + e t M := label_swap t M _ _

omit [Fintype ι] [DecidableEq ι] in
lemma largeLabels_swap {T : ℝ} (h : 0 ≤ T) (t : K) (M : Mtx K m) (I J : Finset (Atom K m ι))
    (l : V K m) : l ∈ largeLabels t M I J (localCutoff T) ↔
      l + e t M ∈ largeLabels t M J I (localCutoff T) := by
  have hp : 0 ≤ localCutoff T := by unfold localCutoff; positivity
  have h₁ (x : Atom K m ι) : atomLabel true t M x = l ↔ atomLabel false t M x = l + e t M := by
    rw [atomLabel_swap, ← eq_sub_iff_add_eq, ZModModule.sub_eq_add]
  have h₂ (x : Atom K m ι) : atomLabel true t M x = l + e t M ↔ atomLabel false t M x = l := by
    rw [atomLabel_swap, add_left_inj]
  simp only [largeLabels, mem_heavyLabels hp, h₂]
  rw [or_comm]
  have he : (I.filter fun x ↦ atomLabel true t M x = l) =
      (I.filter fun x ↦ atomLabel false t M x = l + e t M) := by
    ext x
    rw [mem_filter,mem_filter,h₁]
  rw [he]

omit [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] in
lemma heavy_swap {T : ℝ} (h : 0 ≤ T) {i r : Lines K m}
    (hm : meet t (B ∘ c) (B ∘ d) i r) :
    heavy T t B c d I J i r ↔ heavy T t B d c J I r i := by
  have he : combined B d c r i = combined B c d i r := add_comm _ _
  rw [heavy, heavy, he, ← (meet_label _ _ _ _ _ _).mp hm, label_swap]
  exact (largeLabels_swap h t _ J I _).symm

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.meet_label
#print axioms ExplicitRIP.Geometry.largeLabels_swap
#print axioms ExplicitRIP.Geometry.heavy_swap
