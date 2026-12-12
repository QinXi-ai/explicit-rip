import CrossGeometryFourier
import DualMoments

/-! # Fourier projection to a restricted frequency -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section


variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}

abbrev Freq (U : Submodule K (V K m)) := Module.Dual K U

/-- The K-linear functional recorded by the first color. -/
def resFreq (U : Submodule K (V K m)) (X : V K m) : Freq U where
  toFun u := (u : V K m) ⬝ᵥ X
  map_add' u v := by rw [Submodule.coe_add, add_dotProduct]
  map_smul' c u := by rw [Submodule.coe_smul_of_tower, smul_dotProduct]; rfl

omit [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] in
lemma resFreq_apply (U : Submodule K (V K m)) (X : V K m) (u : U) :
    resFreq U X u = (u : V K m) ⬝ᵥ X := rfl

omit [Algebra (ZMod 2) K] [DecidableEq K] in
theorem card_freq (U : Submodule K (V K m)) :
    Nat.card (Freq U) = Fintype.card U :=
  (Nat.card_congr (Module.finBasis K U).toDualEquiv.toEquiv.symm).trans
    Nat.card_eq_fintype_card

omit [DecidableEq K] in
lemma freq_character (ht : t ≠ 0) (U : Submodule K (V K m)) (r : Freq U) (X : V K m) :
    ∑ u : U, χ (t⁻¹ * (r u + ((u : V K m) ⬝ᵥ X))) =
      if resFreq U X = r then (Fintype.card U : ℂ) else 0 := by
  let f := r + resFreq U X
  change ∑ u, χ (t⁻¹ * f u) = _
  by_cases h : resFreq U X = r
  · rw [ite_eq_left h]
    simp only [f, h, ZModModule.add_self, LinearMap.zero_apply, mul_zero, χ_zero,
      sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  have hf : f ≠ 0 := by
    intro he
    apply h
    exact (sub_eq_zero.mp (by rw [ZModModule.sub_eq_add, add_comm]; exact he))
  have hx : ∃ x, f x ≠ 0 := by
    by_contra! hx
    exact hf (LinearMap.ext hx)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨a,ha⟩ := Algebra.trace_surjective (ZMod 2) K 1
  let z := ((t*a)/(f x)) • x
  have hz : χ (t⁻¹ * f z) = -1 := by
    unfold z
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx, inv_mul_cancel_left₀ ht, χ, ha]
    simp
  have hs := Equiv.sum_comp (Equiv.addRight z) (fun u ↦ χ (t⁻¹ * f u))
  simp only [Equiv.coe_addRight, map_add, mul_add, χ_add, hz, mul_neg_one,
    sum_neg_distrib] at hs
  exact (mul_eq_zero.mp (show (2:ℂ) * ∑ u, χ (t⁻¹ * f u) = 0 from by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hs.symm)).resolve_left (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Average over translates with the prescribed character. -/
def freqAverage (U : Submodule K (V K m)) (t : K) (y : V K m)
    (r : Freq U) (f : V K m → E) (w : V K m) : E :=
  (Fintype.card U : ℂ)⁻¹ • ∑ u : U,
    χ (t⁻¹ * (r u + ((u : V K m) ⬝ᵥ y))) • f (w + u)

omit [DecidableEq K] in
lemma shift_fourier (t : K) (y X u : V K m) (f : V K m → E) :
    lineFourier t y (fun w ↦ f (w+u)) X =
      χ (t⁻¹ * (u ⬝ᵥ (X+y))) • lineFourier t y f X := by
  rw [lineFourier, lineFourier, smul_comm _ (normFactor K m)]
  congr 1
  rw [smul_sum]
  refine Fintype.sum_equiv (Equiv.addRight u) _ _ (fun w ↦ ?_)
  simp only [Equiv.coe_addRight, smul_smul, ← χ_add, ← mul_add, ← add_dotProduct,
    add_left_comm u w u, ZModModule.add_self, add_zero]

omit [DecidableEq K] in
lemma phase_aggregate (U : Submodule K (V K m)) (t : K)
    (y X : V K m) (r : Freq U) (f : V K m → E) :
    lineFourier t y (freqAverage U t y r f) X =
      (Fintype.card U : ℂ)⁻¹ • ∑ u : U,
        χ (t⁻¹ * (r u + ((u : V K m) ⬝ᵥ y))) •
        lineFourier t y (fun w ↦ f (w+u)) X := by
  simp only [lineFourier, freqAverage, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun w _ ↦ by
    simp only [smul_smul]
    congr 1
    ring

omit [DecidableEq K] in
theorem freqAverage_multiplier (ht : t ≠ 0) (U : Submodule K (V K m))
    (y X : V K m) (r : Freq U) (f : V K m → E) :
    lineFourier t y (freqAverage U t y r f) X =
      if resFreq U X = r then lineFourier t y f X else 0 := by
  rw [phase_aggregate]
  have he (u : U) :
      (r u + ((u:V K m) ⬝ᵥ y)) + ((u:V K m) ⬝ᵥ (X+y)) = r u + ((u:V K m) ⬝ᵥ X) := by
    rw [dotProduct_add, add_add_add_comm, ZModModule.add_self, add_zero]
  simp only [shift_fourier, smul_smul, ← χ_add, ← mul_add, he, ← sum_smul]
  rw [freq_character ht]
  split
  · rw [inv_mul_cancel₀, one_smul]
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_zero, zero_smul]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.card_freq
#print axioms ExplicitRIP.Geometry.freq_character
#print axioms ExplicitRIP.Geometry.freqAverage_multiplier
