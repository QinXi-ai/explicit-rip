import ClassSplit

/-! # Error unit for further restrictions of two class inputs -/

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

variable {L δ : ℝ}

def charge (T L δ : ℝ) (Y : Type) [Fintype Y] (f g : Signal K m ι κ) :=
  (smallCost T Y + missCost T L δ) * Real.sqrt (signalEn f) * Real.sqrt (signalEn g)

omit [DecidableEq Y] in
lemma smallCost_nonneg (hT : 0 < T) (Y : Type) [Fintype Y] : 0 ≤ smallCost T Y := by
  unfold smallCost
  positivity

lemma missCost_nonneg (T L δ : ℝ) : 0 ≤ missCost T L δ :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [CharP K 2] [DecidableEq ι]
    [DecidableEq Y] in
lemma charge_nonneg (hT : 0 < T) (L δ : ℝ) (Y : Type) [Fintype Y] (f g : Signal K m ι κ) :
    0 ≤ charge T L δ Y f g :=
  mul_nonneg (mul_nonneg (add_nonneg (smallCost_nonneg hT Y) (missCost_nonneg _ _ _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [CharP K 2] [DecidableEq ι]
    [DecidableEq Y] in
lemma charge_symm (T L δ : ℝ) (Y : Type) [Fintype Y] (f g : Signal K m ι κ) :
    charge T L δ Y f g = charge T L δ Y g f := mul_right_comm _ _ _

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [CharP K 2] [DecidableEq ι]
    [DecidableEq Y] in
lemma charge_mono {f' g' : Signal K m ι κ} (hT : 0 < T)
    (hf : signalEn f' ≤ signalEn f) (hg : signalEn g' ≤ signalEn g) :
    charge T L δ Y f' g' ≤ charge T L δ Y f g := by
  have hp := add_nonneg (smallCost_nonneg hT Y) (missCost_nonneg T L δ)
  unfold charge
  gcongr

omit [Field K] [Algebra (ZMod 2) K] [DecidableEq K] [CharP K 2] [DecidableEq ι]
    [DecidableEq Y] in
lemma charge_miss (hT : 0 < T) (L δ : ℝ) (f g : Signal K m ι κ) (Y : Type) [Fintype Y] :
    missCost T L δ * Real.sqrt (signalEn f) * Real.sqrt (signalEn g) ≤ charge T L δ Y f g :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (smallCost_nonneg hT Y)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem charge_light (h : Sound D T) (hN : D.rect N) (hf : active I f) (hg : active J g)
    (L δ : ℝ) : ‖D.form N f g - D.big T I J N f g‖ ≤ charge T L δ Y f g := by
  rw [form_split D T I J N, add_sub_cancel_right]
  exact (light_bound h hN hf hg).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (missCost_nonneg T L δ))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

lemma norm_break (a b c : ℂ) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
  simpa only [dist_eq_norm] using dist_triangle a b c

lemma join_three {a b c d : ℂ} {x y z : ℝ}
    (hu : ‖a-b‖ ≤ x) (hv : ‖b-c‖ ≤ y) (hw : ‖d-c‖ ≤ z) :
    ‖a-d‖ ≤ x+y+z := by
  rw [norm_sub_rev d c] at hw
  exact (norm_break a c d).trans (add_le_add
    ((norm_break a b c).trans (add_le_add hu hv)) hw)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.charge_mono
#print axioms ExplicitRIP.Geometry.charge_light
#print axioms ExplicitRIP.Geometry.join_three
