import ClassContact

/-! # Uniform small-block bound after class and color splitting -/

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

def smallCost (T : ℝ) (Y : Type) [Fintype Y] :=
  (Fintype.card Y : ℝ)^2 * 4 * T^(-(8:ℝ)/1000)

def Contact.light (D : Contact K m ι κ Y) (T : ℝ) (I J : Finset (Atom K m ι))
    (N : Lines K m → Lines K m → Prop) (f g : Signal K m ι κ) :=
  D.form (fun i r ↦ ¬D.heavyAt T I J i r ∧ N i r) f g

omit [CharP K 2] [DecidableEq ι] [Fintype κ] [DecidableEq Y] [Fintype Y] in
lemma light_iff {x y : Atom K m ι} {i j : Y}
    (hx : D.c x.1.2.1 = i) (hy : D.d y.1.2.1 = j) :
    ¬ D.heavyAt T I J (lineOf D.t x.1) (lineOf D.t y.1) ↔
      atomLabel false D.t (D.B i + D.B j) y ∈ lightLabels T D.t (D.B i + D.B j) I J := by
  simp only [Contact.heavyAt,heavy,combined,lineOf,hx,hy,lightLabels,mem_sdiff,mem_univ,
    true_and,atomLabel,Bool.false_eq_true,↓reduceIte]

def byColor (c : V K m → Y) (I : Finset (Atom K m ι)) (i : Y) :=
  I.filter fun x ↦ c x.1.2.1 = i

set_option maxHeartbeats 600000 in
omit [Fintype Y] in
lemma light_color (h : Sound D T) (hN : MaskRect (fun i : Lines K m ↦ D.c i.1)
    (fun r : Lines K m ↦ D.d r.1) N) (I J : Finset (Atom K m ι)) (i j : Y)
    (f g : Signal K m ι κ) :
    ‖∑ x ∈ byColor D.c I i, ∑ y ∈ byColor D.d J j,
      if ¬D.heavyAt T I J (lineOf D.t x.1) (lineOf D.t y.1) ∧
        N (lineOf D.t x.1) (lineOf D.t y.1) then D.term f g x y else 0‖ ≤
      4 * T^(-(8:ℝ)/1000) * Real.sqrt (signalEn f) * Real.sqrt (signalEn g) := by
  obtain ⟨P,Q,hpq⟩ := hN i j
  refine le_trans (le_of_eq (congrArg norm ?_))
    (light_fixed (B:=D.B ∘ D.c) (D:=D.B ∘ D.d)
      (A:=byColor D.c I i) (F:=byColor D.d J j) (M:=D.B i+D.B j)
      h.hag h.ht (fun _ ↦ h.hB _) (fun _ ↦ h.hB _) ?_
      (filter_subset _ _) (filter_subset _ _) h.hT h.hu h.hG
      (fun x ↦ P (lineOf D.t x.1)) (fun y ↦ Q (lineOf D.t y.1)) f g)
  · refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    have hi : D.c x.1.2.1 = i := (mem_filter.mp hx).2
    have hj : D.d y.1.2.1 = j := (mem_filter.mp hy).2
    have hm := hpq (lineOf D.t x.1) (lineOf D.t y.1) hi hj
    simp only [light_iff (D:=D) (x:=x) (y:=y) hi hj,hm,Contact.term]
  · intro x hx y hy
    simp only [Function.comp_apply, (mem_filter.mp hx).2, (mem_filter.mp hy).2]

omit [DecidableEq Y] in
theorem square_sum_bound (F : Y → Y → ℂ) (c : ℝ) (h : ∀ i j, ‖F i j‖ ≤ c) :
    ‖∑ i, ∑ j, F i j‖ ≤ (Fintype.card Y : ℝ)^2 * c := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s:=univ) fun i _ ↦ (norm_sum_le _ (F i)).trans
    (sum_le_sum (s:=univ) fun j _ ↦ h i j)).trans_eq ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  ring

set_option maxHeartbeats 500000 in
theorem light_bound (h : Sound D T) (hN : MaskRect (fun i : Lines K m ↦ D.c i.1)
    (fun r : Lines K m ↦ D.d r.1) N) (hf : active I f) (hg : active J g) :
    ‖D.light T I J N f g‖ ≤
      smallCost T Y * Real.sqrt (signalEn f) * Real.sqrt (signalEn g) := by
  rw [Contact.light, form_active _ _ hf hg,split_colors
    (fun x : Atom K m ι ↦ D.c x.1.2.1) (fun y : Atom K m ι ↦ D.d y.1.2.1)]
  refine (square_sum_bound _ (4 * T^(-(8:ℝ)/1000) *
    Real.sqrt (signalEn f) * Real.sqrt (signalEn g)) ?_).trans_eq ?_
  · intro i j
    refine le_trans (le_of_eq (congrArg norm ?_)) (light_color h hN I J i j f g)
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases hp : ¬D.heavyAt T I J (lineOf D.t x.1) (lineOf D.t y.1) ∧
        N (lineOf D.t x.1) (lineOf D.t y.1)
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
  · unfold smallCost
    ring

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.light_color
#print axioms ExplicitRIP.Geometry.light_bound
