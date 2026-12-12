import CubicPlaneRank
import CubicPadding
import CubicQuadratic

/-! # Affine bias when many directions lie in a plane -/

open Module ExplicitRIP.Walsh Real

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2

/-- The loss of 15 in the rank costs a bounded factor here. For small
extensions the upper bound on the source dimension suffices on its own. -/
private lemma plane_rate {r n d l : ℕ} (hr : 2*r ≤ 3*n) (hd : 8*r ≤ 8*d+n)
    (hl : 2*d ≤ l + 2*n + 15) :
    (2 : ℝ)^(-((l : ℝ)/2)) ≤
      4 * √((r : ℝ)+1) * (2 : ℝ)^((4*(n : ℝ)-3*(r : ℝ))/8) := by
  have h : 3*r ≤ 4*n + 4*l + 16 := by omega
  have he : 3*(r : ℝ) ≤ 4*(n : ℝ) + 4*(l : ℝ) + 16 := by exact_mod_cast h
  calc
    _ ≤ (2 : ℝ)^((2 : ℝ) + (4*(n : ℝ)-3*(r : ℝ))/8) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith only [he]
    _ = 4 * (2 : ℝ)^((4*(n : ℝ)-3*(r : ℝ))/8) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.mpr (by simp))

variable {E : Type} [Field E] [Fintype E] [Algebra k E] [CharP E 2]

/-- Average the uniform quadratic estimate over cosets of the intersection. -/
theorem plane_bias_of_intersection (H : Submodule E (Fin 3 → E)) (hH : finrank E H = 2)
    (W : Submodule k (Fin 3 → E)) (x₀ : Fin 3 → E) (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0)
    (hr' : 2*finrank k W ≤ 3*finrank k E)
    (hd : 8*finrank k W ≤ 8*finrank k ↥(W ⊓ H.restrictScalars k) + finrank k E) :
    |∑ x ∈ pts W, (-1 : ℝ) ^ (ℓ (cubic (x₀+x))).val| ≤
      (4 * √((finrank k W : ℝ)+1) *
        (2 : ℝ) ^ ((4 * (finrank k E : ℝ) - 3 * (finrank k W : ℝ)) / 8)) *
        (pts W).card := by
  let U := W ⊓ H.restrictScalars k
  refine affine_average (show U ≤ W from inf_le_left) x₀
    (fun x ↦ (-1 : ℝ) ^ (phaseBit ℓ x).val) ?_
  intro z
  obtain ⟨B, hB, hRank⟩ := plane_rank H hH z ℓ hℓ U inf_le_right
  refine (quadratic_sum U (phaseBit ℓ) z B hB).trans ?_
  exact mul_le_mul_of_nonneg_right (plane_rate hr' hd hRank) (pts_pos U).le

/-- The plane case of the cubic bias estimate in the stated dimension range. -/
theorem plane_bias (H : Submodule E (Fin 3 → E)) (hH : finrank E H = 2)
    (W : Submodule k (Fin 3 → E)) (x₀ : Fin 3 → E) (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0)
    (_hn : 100 ≤ finrank k E) (_hr : 147 * finrank k E ≤ 100 * finrank k W)
    (hr' : 2*finrank k W ≤ 3*finrank k E)
    (hd : 8*finrank k W ≤ 8*finrank k ↥(W ⊓ H.restrictScalars k) + finrank k E) :
    |∑ x ∈ pts W, (-1 : ℝ) ^ (ℓ (cubic (x₀+x))).val| ≤
      (4 * √((finrank k W : ℝ)+1) *
        (2 : ℝ) ^ ((4 * (finrank k E : ℝ) - 3 * (finrank k W : ℝ)) / 8)) *
        (pts W).card :=
  plane_bias_of_intersection H hH W x₀ ℓ hℓ hr' hd

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.plane_bias
