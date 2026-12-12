import ClassCharge

/-! # Point restrictions preserving every matched heavy contribution -/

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

def Contact.agree (D : Contact K m ι κ Y) (T : ℝ) (I J : Finset (Atom K m ι))
    (g g' : Signal K m ι κ) : Prop :=
  ∀ i x, D.heavyAt T I J i (lineOf D.t x.1) → g x = g' x

variable {f' g' : Signal K m ι κ}

theorem restrict_pair (h : Sound D T) (L δ : ℝ) (hf : active I f) (hg : active J g)
    (hf' : active I f') (hg' : active J g')
    (he : signalEn f' ≤ signalEn f) (he' : signalEn g' ≤ signalEn g)
    (hl : D.rev.agree T J I f f') (hr : D.agree T I J g g') :
    ‖D.full f g - D.full f' g'‖ ≤ 2 * charge T L δ Y f g := by
  have hb : D.big T I J (fun _ _ ↦ True) f g = D.big T I J (fun _ _ ↦ True) f' g' := by
    refine big_unchanged h fun x y hm hh ↦ ⟨hl (lineOf D.t y.1) x ?_, hr _ _ hh⟩
    exact (heavy_swap (B:=D.B) (c:=D.c) (d:=D.d) (t:=D.t)
      (i:=lineOf D.t x.1) (r:=lineOf D.t y.1) h.hT.le hm).mp hh
  have hx := charge_light h (rect_all D) hf hg L δ
  have hy := (charge_light h (rect_all D) hf' hg' L δ).trans (charge_mono h.hT he he')
  rw [hb] at hx
  rw [norm_sub_rev] at hy
  rw [two_mul, Contact.full, Contact.full]
  exact (norm_break _ _ _).trans (add_le_add hx hy)

omit [DecidableEq K] [CharP K 2] [DecidableEq ι] [DecidableEq Y] [Fintype Y] in
lemma full_add_left (D : Contact K m ι κ Y) (f f' g : Signal K m ι κ) :
    D.full (f + f') g = D.full f g + D.full f' g := by
  simp only [Contact.full,Contact.form,Contact.term,oneTerm,gram,Pi.add_apply,
    map_add,add_mul,mul_add,sum_add_distrib,↓reduceIte]

omit [DecidableEq K] [CharP K 2] [DecidableEq ι] [DecidableEq Y] [Fintype Y] in
lemma full_add_right (D : Contact K m ι κ Y) (f g g' : Signal K m ι κ) :
    D.full f (g + g') = D.full f g + D.full f g' := by
  simp only [Contact.full,Contact.form,Contact.term,oneTerm,gram,Pi.add_apply,
    mul_add,sum_add_distrib,↓reduceIte]

omit [DecidableEq K] [CharP K 2] [DecidableEq ι] [DecidableEq Y] [Fintype Y] in
theorem full_decompose (D : Contact K m ι κ Y)
    {E J Z O E' J' Z' O' : Signal K m ι κ}
    (hf : E + O = f) (hg : E' + O' = g) (hl : J + Z = O) (hr : J' + Z' = O') :
    D.full f g =
      D.full E E' + D.full E J' + D.full J E' + D.full E Z' + D.full Z E' + D.full O O' := by
  rw [← hf, ← hg, full_add_left, full_add_right, full_add_right]
  rw [show D.full E O' = D.full E J' + D.full E Z' by rw [← hr,full_add_right],
      show D.full O E' = D.full J E' + D.full Z E' by rw [← hl,full_add_left]]
  abel

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.restrict_pair
#print axioms ExplicitRIP.Geometry.full_decompose
