import CubicPadding
import LocalTheorem

/-!
# Walsh modulation from cubic output bias

A fixed binary basis identifies each label space with its dual. Its
characters give the normalized Walsh columns. The signs are computed
from 224 field coefficients read from the padded cubic output.
-/

open Filter Finset Module Real
open scoped ComplexConjugate

namespace ExplicitRIP.Walsh
noncomputable section

local notation "k" => ZMod 2

/-- The dot product in a fixed binary basis. -/
def walshPair (F : Type) [AddCommGroup F] [Module k F] [Fintype F] :
    F →ₗ[k] F →ₗ[k] k :=
  (finBasis k F).toDualEquiv.toLinearMap

theorem walshPair_separating (F : Type) [AddCommGroup F] [Module k F] [Fintype F] :
    (walshPair F).SeparatingLeft := by
  intro x hx
  apply (finBasis k F).toDualEquiv.injective
  rw [map_zero]
  exact LinearMap.ext hx

/-- The Walsh character indexed by l, normalized to unit Euclidean norm. -/
def walshColumns (F : Type) [AddCommGroup F] [Module k F] [Fintype F]
    (l : F) : EuclideanSpace ℂ F :=
  WithLp.toLp 2 fun i ↦ ((√(Fintype.card F : ℝ))⁻¹ : ℝ) * χ (walshPair F) l i

variable {F : Type} [AddCommGroup F] [Module k F] [Fintype F]

theorem walshColumns_flat (l i : F) :
    ‖walshColumns F l i‖ = (√(Fintype.card F : ℝ))⁻¹ := by
  rw [walshColumns, PiLp.toLp_apply, norm_mul, norm_χ, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem walshColumns_orthonormal (F : Type) [AddCommGroup F] [Module k F] [Fintype F] :
    Orthonormal ℂ (walshColumns F) := by
  classical
  let a := (√(Fintype.card F : ℝ))⁻¹
  have hnorm : (a : ℂ)^2 * (Fintype.card F : ℂ) = 1 := by
    unfold a
    rw [← Complex.ofReal_pow, inv_pow, sq_sqrt (by positivity), Complex.ofReal_inv,
      Complex.ofReal_natCast, inv_mul_cancel₀]
    exact_mod_cast Fintype.card_ne_zero
  rw [orthonormal_iff_ite]
  intro l j
  calc
    _ = (a : ℂ)^2 * ∑ i, χ (walshPair F) j i * conj (χ (walshPair F) l i) := by
      rw [PiLp.inner_apply, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [walshColumns, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      unfold a
      ring
    _ = _ := by
      rw [orthogonality _ (walshPair_separating F)]
      by_cases h : l = j
      · simpa only [h, ite_true] using hnorm
      rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

end
end ExplicitRIP.Walsh

namespace ExplicitRIP.Cubic
open ExplicitRIP.Walsh
noncomputable section
local notation "k" => ZMod 2

section Columns
variable {G E F : Type} [AddCommGroup G] [Module k G]
variable [Field E] [Module k E] [Fintype E] [Field F] [Module k F] [Fintype F]

private lemma output_budget {m ν : ℕ} (hν : 6400 * m ≤ 3 * ν) : 224 * m ≤ ν :=
  seed_budget_224 (by omega)

/-- The signs at the T labels, using the first coordinate to read a bit. -/
def cubicSigns (p : G →ₗ[k] (Fin 3 → E)) (hν : 6400 * finrank k F ≤ 3 * finrank k E) :
    G → F → ℝ :=
  seedSigns (seedProjection (output_budget hν) ∘ paddedCubic p) (seedBit F)

/-- The columns of the signed Walsh matrix at each physical point. -/
def cubicColumns (p : G →ₗ[k] (Fin 3 → E)) (hν : 6400 * finrank k F ≤ 3 * finrank k E) :
    G → F → EuclideanSpace ℂ F :=
  signColumns (cubicSigns p hν) (walshColumns F)

theorem cubicSigns_sq (p : G →ₗ[k] (Fin 3 → E)) (hν : 6400 * finrank k F ≤ 3 * finrank k E)
    (x : G) (i : F) : (cubicSigns p hν x i)^2 = 1 :=
  seedSigns_sq _ _ x i

theorem CubicBias.signBias [Fintype G] [DecidableEq G] (hb : CubicBias E)
    {p : G →ₗ[k] (Fin 3 → E)} (hp : Function.Injective p)
    {T : ℝ} (hF : (Fintype.card F : ℝ) = T) (hlarge : (2 : ℝ)^21 ≤ T)
    (hν : 6400 * finrank k F ≤ 3 * finrank k E)
    (hν' : 3 * finrank k E < 6400 * finrank k F + 6) :
    SignBias (cubicSigns p hν) 224 (T^3200 / T^39) (T^118)⁻¹ :=
  (hb.linearBias hp hF hlarge hν hν').projected_seedSigns (output_budget hν) seedBit_ne_zero

end Columns

/-- The local operator and tensor line bounds hold uniformly for every
linear embedding into E³ once the cubic estimate holds on E. -/
theorem eventually_local_of_cubicBias :
    ∀ᶠ T : ℝ in atTop,
      ∀ {G E F : Type} [AddCommGroup G] [Module k G] [Fintype G] [DecidableEq G]
        [Field E] [Module k E] [Fintype E] [Field F] [Module k F] [Fintype F] [DecidableEq F],
      (Fintype.card F : ℝ) = T → (Fintype.card G : ℝ) = T^6400 →
      ∀ hν : 6400 * finrank k F ≤ 3 * finrank k E,
      3 * finrank k E < 6400 * finrank k F + 6 →
      CubicBias E → ∀ p : G →ₗ[k] (Fin 3 → E), Function.Injective p →
      LocalBounds T (cubicColumns p hν) := by
  filter_upwards [eventually_local_of_signBias, eventually_ge_atTop ((2 : ℝ)^21)]
    with T hlocal hlarge
  intro G E F _ _ _ _ _ _ _ _ _ _ _ hF hG hν hν' hb p hp
  have horder : (Fintype.card G : ℝ) = (T^3200)^2 := by rw [hG, ← pow_mul]
  exact hlocal hF horder _ _ (cubicSigns_sq p hν) walshColumns_flat
    (walshColumns_orthonormal F) (hb.signBias hp hF hlarge hν hν')

/-- Specialization to the zero extension in fixed binary bases. -/
theorem eventually_local_zeroPadding :
    ∀ᶠ T : ℝ in atTop,
      ∀ {G E F : Type} [AddCommGroup G] [Module k G] [Fintype G] [DecidableEq G]
        [Field E] [Module k E] [Fintype E] [Field F] [Module k F] [Fintype F] [DecidableEq F],
      ∀ (hF : (Fintype.card F : ℝ) = T) (hG : (Fintype.card G : ℝ) = T^6400)
        (hν : 6400 * finrank k F ≤ 3 * finrank k E),
      3 * finrank k E < 6400 * finrank k F + 6 →
      CubicBias E → LocalBounds T (cubicColumns (zeroPadding (padding_bound hF hG hν)) hν) := by
  filter_upwards [eventually_local_of_cubicBias] with T hlocal
  intro G E F _ _ _ _ _ _ _ _ _ _ _ hF hG hν hν' hb
  exact hlocal hF hG hν hν' hb _ (zeroPadding_injective (padding_bound hF hG hν))

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Walsh.walshPair_separating
#print axioms ExplicitRIP.Walsh.walshColumns_flat
#print axioms ExplicitRIP.Walsh.walshColumns_orthonormal
#print axioms ExplicitRIP.Cubic.cubicSigns_sq
#print axioms ExplicitRIP.Cubic.CubicBias.signBias
#print axioms ExplicitRIP.Cubic.eventually_local_of_cubicBias
#print axioms ExplicitRIP.Cubic.eventually_local_zeroPadding

