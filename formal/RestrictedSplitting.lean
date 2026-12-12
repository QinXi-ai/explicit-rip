import RestrictedProjection
import AssemblyProjection

/-! # Energy identities for the commuting tests -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly
variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [Algebra (ZMod 2) K] [DecidableEq K] [InnerProductSpace ℂ E] in
lemma slices_en (t : K) (f : Plane K m → E) :
    ∑ p, en (lineSlice t p f) = en f := by
  unfold en
  rw [← (foliation (m:=m) t).sum_comp (fun x ↦ ‖f x‖^2), Fintype.sum_prod_type]
  rfl

lemma plane_energy (ht : t ≠ 0) (y : V K m) (f : Plane K m → E) :
    ∑ p, ∑ X, ‖lineFourier t y (lineSlice t p f) X‖^2 = en f := by
  simp only [lineFourier_parseval ht]
  exact slices_en t f

omit [DecidableEq K] in
lemma fourier_sub (t : K) (y p X : V K m) (f g : Plane K m → E) :
    lineFourier t y (lineSlice t p (f-g)) X =
      lineFourier t y (lineSlice t p f) X - lineFourier t y (lineSlice t p g) X := by
  simp only [lineFourier, lineSlice, Pi.sub_apply, smul_sub, sum_sub_distrib]

lemma plane_ext (ht : t ≠ 0) (y : V K m) (f g : Plane K m → E)
    (h : ∀ p X, lineFourier t y (lineSlice t p f) X = lineFourier t y (lineSlice t p g) X) :
    f = g := by
  have he (p : V K m) : lineSlice t p f = lineSlice t p g := by
    rw [← lineInverse_lineFourier ht y (lineSlice t p f), funext (h p),
      lineInverse_lineFourier ht]
  funext x
  simpa only [lineSlice, intercept, sub_add_cancel, Prod.mk.eta]
    using congrFun (he (intercept t x)) x.2

theorem testProj_projector (ht : t ≠ 0) (U : Submodule K (V K m))
    (y : V K m) (D : V K m → Finset (Freq U)) :
    Projector en (testProj (E:=E) U t y D) := by
  constructor
  · intro f
    refine plane_ext ht y _ _ fun p X ↦ ?_
    simp only [testProj_multiplier ht]
    split <;> rfl
  · intro f
    rw [← plane_energy ht y, ← plane_energy ht y (testProj U t y D f),
      ← plane_energy ht y (f - testProj U t y D f), ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun X _ ↦ ?_
    simp only [fourier_sub, testProj_multiplier ht]
    split <;> simp

theorem testProj_en (ht : t ≠ 0) (U : Submodule K (V K m))
    (y : V K m) (D : V K m → Finset (Freq U)) (f : Plane K m → E) :
    en (testProj U t y D f) = ∑ p, ∑ X with resFreq U X ∈ D p,
      ‖lineFourier t y (lineSlice t p f) X‖^2 := by
  rw [← plane_energy ht y]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [testProj_multiplier ht]
  split <;> simp

omit [DecidableEq K] in
/-- A map on the vector coordinates commutes with every spatial test. -/
theorem testProj_lift (U : Submodule K (V K m)) (t : K) (y : V K m)
    (D : V K m → Finset (Freq U)) (P : E →ₗ[ℂ] E) (f : Plane K m → E) :
    testProj U t y D (fun x ↦ P (f x)) = fun x ↦ P (testProj U t y D f x) := by
  funext x
  simp only [testProj_apply, map_sum, map_smul]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.testProj_projector
#print axioms ExplicitRIP.Geometry.testProj_en
#print axioms ExplicitRIP.Geometry.testProj_lift
