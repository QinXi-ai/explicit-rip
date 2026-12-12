import SignListColumnsRip
import ClassContact
import CubicModulation

/-! # Actual common-coordinate matrices from the middle basis and the modulation -/

open Finset Real ExplicitRIP.Geometry
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

variable {K X L : Type}
variable {Y ι : Type} {m : ℕ} [Field K] [Fintype K] [Algebra (ZMod 2) K] [Fintype ι]
variable (M : Y → Mtx K m) (c : K → X → L → V K m → Y)
variable (u : Free K m → ι → EuclideanSpace ℂ ι)

/-- A column takes its modulation basis from its own second and third
coordinates, while the middle basis uses the second coordinate alone. -/
def modulated (a : K) (s : X) (τ : L) (p x : Atom K m ι) : ℂ :=
  middle a (M ∘ c a s τ) p.1 x.1 * u x.1.2 x.2 p.2

theorem modulated_gram (a : K) (s : X) (τ : L) (g : K) (r : X) (σ : L)
    (x y : Atom K m ι) :
    (∑ p, conj (modulated M c u a s τ p x) * modulated M c u g r σ p y) =
      entries a g (M ∘ c a s τ) (M ∘ c g r σ) u x y := by
  rw [Fintype.sum_prod_type, entries, cross, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, sum_mul_sum]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ ?_
  have hstar (z : ℂ) : star z = conj z := rfl
  simp only [modulated, map_mul, Pi.star_apply, hstar]
  ring

omit [Algebra (ZMod 2) K] in
lemma middle_amplitude :
    normFactor K m ^ 3 = (↑(√(Fintype.card (Point K m) : ℝ)) : ℂ)⁻¹ := by
  simp only [normFactor, Point, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul, mul_inv]
  ring

theorem modulated_flat {T₀ : ℝ} (hι : (Fintype.card ι : ℝ) = T₀) (hf : Cubic.RealFlat T₀ u)
    (a : K) (s : X) (τ : L) (p x : Atom K m ι) :
    modulated M c u a s τ p x = (↑(√(Fintype.card (Atom K m ι) : ℝ)) : ℂ)⁻¹ ∨
    modulated M c u a s τ p x = -(↑(√(Fintype.card (Atom K m ι) : ℝ)) : ℂ)⁻¹ := by
  unfold modulated
  apply flat_product (Point K m) ι
  · rw [← middle_amplitude]
    exact middle_flat _ _ _ _
  · simpa only [hι, Complex.ofReal_inv] using hf x.1.2 x.2 p.2

variable [CharP K 2] [DecidableEq K] [DecidableEq ι]

lemma modulated_orthogonal (ho : ∀ x, Orthonormal ℂ (u x)) (a : K) (s : X) (τ : L)
    (x y : Atom K m ι) :
    (∑ p, conj (modulated M c u a s τ p x) * modulated M c u a s τ p y) =
      if x = y then 1 else 0 := by
  rw [modulated_gram, entries, middle_orthogonal]
  obtain ⟨x,i⟩ := x
  obtain ⟨y,j⟩ := y
  by_cases he : x = y
  · subst y
    simp [orthonormal_iff_ite.mp (ho x.2) i j]
  · simp [he]

theorem modulated_data {T₀ : ℝ} (hι : (Fintype.card ι : ℝ) = T₀) (hf : Cubic.RealFlat T₀ u)
    (hu : Walsh.LocalBounds T₀ u) : ClassData (modulated M c u) :=
  ⟨modulated_flat M c u hι hf, modulated_orthogonal M c u hu.orthogonal⟩

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.modulated_gram
#print axioms ExplicitRIP.SignList.modulated_data

