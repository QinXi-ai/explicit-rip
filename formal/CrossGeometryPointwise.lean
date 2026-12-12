import CrossGeometryBasis
import CrossGeometrySquare

/-! # The exact pointwise cross matrix -/

open Finset
open scoped Matrix

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {m : ℕ} {a g t : K}

lemma vec_add_zero {x y : V K m} : x+y = 0 ↔ x = y := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

/-- The v₂ sum determines v₃ uniquely for distinct class directions. -/
lemma forced_third (ht : t ≠ 0) (u v d : V K m) :
    t^2 • u + t • v + d = 0 ↔ v = t • u + t⁻¹ • d := by
  have h : t^2 • u + t • v + d = t • (v + (t • u + t⁻¹ • d)) := by
    rw [smul_add, smul_add, smul_inv_smul₀ ht, smul_smul, sq]
    ac_rfl
  rw [h, smul_eq_zero, or_iff_right ht, vec_add_zero]

omit [Algebra (ZMod 2) K] in
private lemma remaining_point [CharP K 2] (t : K) (B : Mtx K m) (d p z u : V K m) :
    remaining B (p + t • z) z u (t • u + t⁻¹ • d) =
      t * (u ⬝ᵥ (B *ᵥ u)) + ((p + t⁻¹ • (B *ᵥ d)) ⬝ᵥ u) +
        t⁻¹ * (z ⬝ᵥ d) := by
  simp only [remaining, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm u (B *ᵥ d)]
  calc
    _ = t * (u ⬝ᵥ (B *ᵥ u)) + ((p ⬝ᵥ u) + t⁻¹ * ((B *ᵥ d) ⬝ᵥ u)) +
          t⁻¹ * (z ⬝ᵥ d) + (t * (z ⬝ᵥ u) + t * (z ⬝ᵥ u)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

variable [Fintype K] [CharP K 2]

lemma remaining_character (t : K) {B : Mtx K m} (hB : B.IsSymm)
    (d p r z w u : V K m) :
    χ (remaining B (p+t • z + (r+t • w)) (z+w) u (t • u + t⁻¹ • d)) =
      χ (((p+r) + (e t B + t⁻¹ • (B *ᵥ d))) ⬝ᵥ u) * χ (t⁻¹ * ((z+w) ⬝ᵥ d)) := by
  rw [add_add_add_comm p (t • z) r (t • w), ← smul_add, remaining_point, χ_add,
    χ_add, χ_quadratic t hB]
  simp only [add_dotProduct, χ_add]
  ring

variable [DecidableEq K]

/-- Formula for an arbitrary pair of physical points in line coordinates.
For each pair of lines the indicator is independent of z and w. -/
theorem cross_eq (hag : a+g=t) (ht : t ≠ 0) {B D : V K m → Mtx K m}
    (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (X y p r z w : V K m) :
    cross a g B D (linePoint t X p z) (linePoint t y r w) =
      if p+r = e t (B X+D y) + t⁻¹ • ((B X+D y) *ᵥ (X+y)) then
        χ (t⁻¹ * ((z+w) ⬝ᵥ (X+y))) / Fintype.card (V K m)
      else 0 := by
  have hq : (Fintype.card (V K m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cross_reduce, hag]
  simp only [linePoint, forced_third ht, sum_ite_eq', mem_univ, ↓reduceIte,
    remaining_character t ((hB X).add (hD y)), ← sum_mul, sum_χ_dot, vec_add_zero]
  split
  · field_simp
  · simp

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.cross_eq
