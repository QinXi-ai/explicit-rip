import CrossGeometryBlock
import CrossGeometryForm

/-! # Line estimates for the common coordinates of the cross matrix -/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod 2) K] {m : ℕ}

/-- The number of retained parameters controls each individual Fourier output. -/
theorem lineFourier_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (t : K) (y : V K m) (f : V K m → E) (P : Finset (V K m))
    (hf : ∀ w, w ∉ P → f w = 0) (X : V K m) :
    ‖lineFourier t y f X‖^2 ≤
      ((P.card:ℝ) / Fintype.card (V K m)) * ∑ w, ‖f w‖^2 := by
  let z (w : V K m) := χ (t⁻¹ * (w ⬝ᵥ (X+y))) • f w
  have hsum : ∑ w, z w = ∑ w ∈ P, z w :=
    (sum_subset (subset_univ P) (fun w _ hw ↦ by simp [z, hf w hw])).symm
  have h : ‖∑ w ∈ P, z w‖^2 ≤ (P.card:ℝ) * ∑ w, ‖f w‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le P z) 2).trans ?_
    have hh := sum_mul_sq_le_sq_mul_sq P (fun _ ↦ (1:ℝ)) (fun w ↦ ‖f w‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hh
    simp only [z, norm_smul, norm_χ, one_mul]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)) (Nat.cast_nonneg _))
  change ‖normFactor K m • ∑ w, z w‖^2 ≤ _
  rw [hsum, norm_smul, mul_pow, normFactor, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card (V K m):ℝ)⁻¹)).trans_eq
    (by ring)

variable [DecidableEq K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Specialize the affine modulation estimate to precisely the z coordinates on
one physical line. The index κ accounts for an arbitrary identity factor. -/
theorem fixedLine {T : ℝ} {u : Free K m → ι → EuclideanSpace ℂ ι}
    (hu : Walsh.LocalBounds T u) (hq : (Fintype.card (V K m) : ℝ) = T^3200)
    (X : V K m) (I : V K m → Finset ι) (κ : Type) [Fintype κ] (v : κ → EuclideanSpace ℂ ι) :
    (∑ k, ∑ z, ∑ i ∈ I z, ‖inner ℂ (u (X,z) i) (v k)‖^2) / T^3200 ≤
      (T^((1:ℝ)/100) * (∑ z, ((I z).card:ℝ)) / (T^3200 * T) + 1/T) *
        (∑ k, ‖v k‖^2) := by
  let H := (LinearMap.fst (ZMod 2) (V K m) (V K m)).ker
  let f (z : V K m) := (X,z)
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have he : Walsh.pts H + {(X, (0 : V K m))} = univ.image f := by
    ext ⟨p,z⟩
    simp [mem_add, H, f, eq_comm]
  have hcard : ((Walsh.pts H).card:ℝ) = T^3200 := by
    rw [← card_add_singleton (Walsh.pts H) (X, (0 : V K m)), he,
      card_image_of_injective _ hf, card_univ, hq]
  have h := hu.line H (X,0) hcard (fun x ↦ I x.2) κ v
  simpa only [he, sum_image hf.injOn, f] using h

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.middle_orthogonal
#print axioms ExplicitRIP.Geometry.cross_eq
#print axioms ExplicitRIP.Geometry.cross_mask_map
#print axioms ExplicitRIP.Geometry.matchedBlock_small
#print axioms ExplicitRIP.Geometry.lineFourier_pointwise
#print axioms ExplicitRIP.Geometry.fixedLine
