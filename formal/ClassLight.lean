import ClassBlock
import AssemblyPartition

/-! # Direct sum of small matched rectangles at two fixed colors -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {M : Mtx K m} {a g : K} {B D : V K m → Mtx K m}
variable {u : Free K m → ι → EuclideanSpace ℂ ι}
variable {A F I J : Finset (Atom K m ι)}

def localCutoff (T : ℝ) := T^3200 * T^((80:ℝ)/100)

def lightLabels (T : ℝ) (t : K) (M : Mtx K m) (I J : Finset (Atom K m ι)) :=
  univ \ largeLabels t M I J (localCutoff T)

def oneTerm (a g : K) (B D : V K m → Mtx K m)
    (u : Free K m → ι → EuclideanSpace ℂ ι) (G : κ → κ → ℂ)
    (f v : Signal K m ι κ) (x y : Atom K m ι) :=
  entries a g B D u x y * gram G (f x) (v y)

omit [Algebra (ZMod 2) K] [Fintype K] [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι] in
lemma atomEn_mono (h : A ⊆ I) (f : Signal K m ι κ) : atomEn A f ≤ atomEn I f :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ en_nonneg _)

variable [CharP K 2]

omit [Fintype ι] [DecidableEq ι] in
theorem cross_off {x y : Atom K m ι} (hag : a+g=t) (ht : t ≠ 0)
    (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (hm : B x.1.2.1 + D y.1.2.1 = M)
    (hne : atomLabel true t M x ≠ atomLabel false t M y) :
    cross a g B D x.1 y.1 = 0 := by
  have hh := cross_eq hag ht hB hD x.1.2.1 y.1.2.1
    (lineOf t x.1).2 (lineOf t y.1).2 x.1.2.2 y.1.2.2
  have hne' : (lineOf t x.1).2 + (lineOf t y.1).2 ≠
      e t M + t⁻¹ • (M *ᵥ (x.1.2.1+y.1.2.1)) :=
    fun h ↦ hne ((label_match _ _ _ _ _ _).mp h)
  rw [hm, ite_eq_right hne'] at hh
  simpa only [lineOf,linePoint,sub_add_cancel,Prod.mk.eta] using hh

omit [Field K] [Algebra (ZMod 2) K] [Fintype K] [CharP K 2] [Fintype ι] [DecidableEq ι] in
lemma piece_en (A : Finset (Atom K m ι)) (l : Atom K m ι → V K m)
    (P : Atom K m ι → Prop) (W : Finset (V K m)) (f : Signal K m ι κ) :
    ∑ w ∈ W, atomEn (piece A l P w) f ≤ atomEn A f :=
  piece_sum A l P W (fun x ↦ en (f x)) (fun _ ↦ en_nonneg _)

set_option maxHeartbeats 700000 in
theorem light_fixed (hag : a+g=t) (ht : t ≠ 0)
    (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (hm : ∀ x ∈ A, ∀ y ∈ F, B x.1.2.1 + D y.1.2.1 = M)
    (ha : A ⊆ I) (hf : F ⊆ J) {T : ℝ} (hT : 0 < T)
    (hu : Walsh.LocalBounds T u) {G : κ → κ → ℂ} (hG : GramBound G)
    (P Q : Atom K m ι → Prop) (f v : Signal K m ι κ) :
    ‖∑ x ∈ A, ∑ y ∈ F, if atomLabel false t M y ∈ lightLabels T t M I J ∧ P x ∧ Q y
      then oneTerm a g B D u G f v x y else 0‖ ≤
      4 * T^(-(8:ℝ)/1000) * Real.sqrt (signalEn f) * Real.sqrt (signalEn v) := by
  let s := atomLabel (ι:=ι) true t M
  let r := atomLabel (ι:=ι) false t M
  let W := lightLabels T t M I J
  let L := piece A s P
  let R := piece F r Q
  rw [split_pieces A F s r P Q W _ (fun x hx y hy hne ↦ by
    simp only [oneTerm, entries, cross_off hag ht hB hD (hm x hx y hy) hne, zero_mul])]
  have he (w) (hw : w ∈ W) :
      ‖∑ x ∈ L w, ∑ y ∈ R w, oneTerm a g B D u G f v x y‖ ≤
        4 * T^(-(8:ℝ)/1000) * Real.sqrt (atomEn (L w) f) * Real.sqrt (atomEn (R w) v) := by
    exact small_rectangle (A:=L w) (F:=R w) (l:=w) (M:=M)
      hag ht hB hD (fun x hx y hy ↦ hm x (mem_piece.mp hx).1 y (mem_piece.mp hy).1)
      (fun _ hx ↦ (mem_piece.mp hx).2.1) (fun _ hy ↦ (mem_piece.mp hy).2.1)
      hT hu (fun _ hx ↦ ha (mem_piece.mp hx).1) (fun _ hy ↦ hf (mem_piece.mp hy).1)
      (mem_sdiff.mp hw).2 hG f v
  refine (pair_bound (a:=fun w ↦ atomEn (L w) f) (b:=fun w ↦ atomEn (R w) v)
    (fun _ _ ↦ atomEn_nonneg _ _) (fun _ _ ↦ atomEn_nonneg _ _) (by positivity) he).trans ?_
  have hL := (piece_en A s P W f).trans (atomEn_le A f)
  have hR := (piece_en F r Q W v).trans (atomEn_le F v)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hL) (by positivity))
    (Real.sqrt_le_sqrt hR) (by positivity) (by positivity)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.cross_off
#print axioms ExplicitRIP.Geometry.light_fixed
