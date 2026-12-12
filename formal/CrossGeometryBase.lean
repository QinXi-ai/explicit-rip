import TracePencilBaseChange
import WalshEnergy

/-! # Binary trace characters, physical points and line Fourier coordinates -/

open Finset
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

abbrev V (K : Type) (m : ℕ) := Fin m → K
abbrev Mtx (K : Type) (m : ℕ) := Matrix (Fin m) (Fin m) K
abbrev Point (K : Type) (m : ℕ) := V K m × V K m × V K m

variable {K : Type} [Field K] {m : ℕ}

def linePoint (t : K) (X p z : V K m) : Point K m := (p + t • z, X, z)

/-- From the label (X,p) and parameter z to the physical point. -/
def lineEquiv (m : ℕ) (t : K) : Point K m ≃ Point K m where
  toFun x := linePoint t x.1 x.2.1 x.2.2
  invFun x := (x.2.1, x.1 - t • x.2.2, x.2.2)
  left_inv x := by simp [linePoint]
  right_inv x := by simp [linePoint]

variable [Algebra (ZMod 2) K]

/-- The complex character of the absolute trace. -/
def χ (x : K) : ℂ := if Algebra.trace (ZMod 2) K x = 0 then 1 else -1

@[simp] lemma norm_χ (x : K) : ‖χ x‖ = 1 := by
  unfold χ
  split <;> simp

@[simp] lemma conj_χ (x : K) : conj (χ x) = χ x := by
  unfold χ
  split <;> simp

@[simp] lemma χ_zero : χ (0:K) = 1 := by simp [χ]

lemma χ_add (x y : K) : χ (x+y) = χ x * χ y := by
  have h (a b : ZMod 2) :
      (if a + b = 0 then (1:ℂ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have h' : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u+v = 0 := by decide
    simp [ha, hb, h' a b ha hb]
  rw [χ, χ, χ, map_add]
  exact h _ _

lemma χ_dot (x y : V K m) :
    χ (x ⬝ᵥ y) = Walsh.χ (TracePencil.traceDot (ZMod 2) K m) x y := rfl

variable [Fintype K]

lemma sum_χ_dot [DecidableEq K] (x : V K m) :
    ∑ y, χ (x ⬝ᵥ y) = if x = 0 then (Fintype.card (V K m) : ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right hx]
  exact Walsh.sum_χ_zero (TracePencil.traceDot (ZMod 2) K m)
    TracePencil.traceDot_nondegenerate.1 hx

/-- Normalization q^(-1/2) of the transform on a single line. -/
def normFactor (K : Type) [Field K] [Fintype K] (m : ℕ) : ℂ :=
  ((Real.sqrt (Fintype.card (V K m) : ℝ) : ℝ) : ℂ)⁻¹

omit [Algebra (ZMod 2) K] in
@[simp] lemma conj_normFactor : conj (normFactor K m) = normFactor K m := by
  simp [normFactor]

omit [Algebra (ZMod 2) K] in
lemma normFactor_sq : normFactor K m ^ 2 = (Fintype.card (V K m) : ℂ)⁻¹ := by
  rw [normFactor, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

omit [Algebra (ZMod 2) K] in
lemma normFactor_cancel :
    normFactor K m * normFactor K m * Fintype.card (V K m) = 1 := by
  rw [← sq, normFactor_sq, inv_mul_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Transform the parameter w of a line to the frequency X. -/
def lineFourier (t : K) (y : V K m) (f : V K m → E) (X : V K m) : E :=
  normFactor K m • ∑ w, χ (t⁻¹ * (w ⬝ᵥ (X+y))) • f w

/-- The transpose has the same real entries as the forward transform. -/
def lineInverse (t : K) (y : V K m) (f : V K m → E) (w : V K m) : E :=
  normFactor K m • ∑ X, χ (t⁻¹ * (w ⬝ᵥ (X+y))) • f X

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.sum_χ_dot
#print axioms ExplicitRIP.Geometry.normFactor_sq
