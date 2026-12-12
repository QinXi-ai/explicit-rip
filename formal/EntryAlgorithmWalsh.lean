import EntryAlgorithmBinary
import SeedLocal
import CrossGeometryBase

/-! # The binary dot product and its normalized Walsh columns -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open Real
namespace Binary
local notation "𝔽" => ZMod 2

def pairing (n : ℕ) [NeZero n] : Scalar n →ₗ[𝔽] Scalar n →ₗ[𝔽] 𝔽 :=
  LinearMap.mk₂ 𝔽 (fun a b ↦ asBits n a ⬝ᵥ asBits n b)
    (by intros; rw [map_add, add_dotProduct])
    (by intros; rw [map_smul, smul_dotProduct])
    (by intros; rw [map_add, dotProduct_add])
    (by intros; rw [map_smul, dotProduct_smul])

theorem separating (n : ℕ) [NeZero n] : (pairing n).SeparatingLeft := by
  intro a ha
  apply (asBits n).injective
  rw [map_zero]
  funext i
  have h : asBits n a ⬝ᵥ asBits n ((asBits n).symm (Pi.single i 1)) = 0 :=
    ha ((asBits n).symm (Pi.single i 1))
  rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h
  exact h

noncomputable def columns (n : ℕ) [NeZero n] (l : Scalar n) : EuclideanSpace ℂ (Scalar n) :=
  WithLp.toLp 2 fun i ↦ ((√(Fintype.card (Scalar n) : ℝ))⁻¹ : ℝ) * Walsh.χ (pairing n) l i

variable {n : ℕ} [NeZero n]

theorem columns_flat (l i : Scalar n) :
    ‖columns n l i‖ = (√(Fintype.card (Scalar n) : ℝ))⁻¹ := by
  rw [columns, PiLp.toLp_apply, norm_mul, Walsh.norm_χ, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem columns_orthonormal (n : ℕ) [NeZero n] : Orthonormal ℂ (columns n) := by
  let a := (√(Fintype.card (Scalar n) : ℝ))⁻¹
  have hnorm : (a : ℂ)^2 * (Fintype.card (Scalar n) : ℂ) = 1 := by
    unfold a
    rw [← Complex.ofReal_pow, inv_pow, sq_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_natCast, inv_mul_cancel₀]
    exact_mod_cast Fintype.card_ne_zero
  rw [orthonormal_iff_ite]
  intro l j
  calc
    _ = (a : ℂ)^2 * ∑ i, Walsh.χ (pairing n) j i * conj (Walsh.χ (pairing n) l i) := by
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [columns, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      unfold a
      ring
    _ = _ := by
      rw [Walsh.orthogonality _ (separating n)]
      by_cases h : l = j
      · simpa only [h, ite_true] using hnorm
      rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

end Binary

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.separating
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.columns_flat
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.columns_orthonormal
