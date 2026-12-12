import FrameScalarBias
import Mathlib.FieldTheory.Finite.GaloisField

/-! # The scalar factor of the auxiliary frame -/

open Finset Real
open scoped ComplexConjugate

namespace ExplicitRIP.Frame
noncomputable section

variable {B I H : Type} [Fintype H]

/-- The scalar columns are indexed by the batch and the position within it. -/
structure ScalarFrame (b : B × I → H → ℝ) : Prop where
  flat : ∀ a x, b a x = (√(Fintype.card H:ℝ))⁻¹ ∨ b a x = -(√(Fintype.card H:ℝ))⁻¹
  unit : ∀ a, ∑ x, b a x * b a x = 1
  orthogonal : ∀ c i j, i ≠ j → ∑ x, b (c,i) x * b (c,j) x = 0
  cross : ∀ c d, c ≠ d → ∀ i j, |∑ x, b (c,i) x * b (d,j) x| ≤ 2 / √(Fintype.card H:ℝ)

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K]

/-- The concrete choice for any two injections into the field of row labels. -/
def scalarRows (t : B ↪ K) (w : I ↪ K) (e : H ≃ K) (a : B × I) (x : H) : ℝ :=
  scalar (t a.1) (w a.2) (e x)

theorem scalarRows_spec [CharP K 2] (t : B ↪ K) (w : I ↪ K) (e : H ≃ K) :
    ScalarFrame (scalarRows t w e) := by
  have h (c d : B) (i j : I) :
      (∑ x, scalarRows t w e (c,i) x * scalarRows t w e (d,j) x) =
        ∑ x, scalar (t c) (w i) x * scalar (t d) (w j) x :=
    e.sum_comp (fun x ↦ scalar (t c) (w i) x * scalar (t d) (w j) x)
  constructor
  · intro a x
    rw [Fintype.card_congr e]
    exact scalar_flat _ _ _
  · rintro ⟨c,i⟩
    rw [h, scalar_unit]
  · intro c i j hij
    rw [h]
    exact scalar_orthogonal _ (w.injective.ne hij)
  · intro c d hcd i j
    rw [h, Fintype.card_congr e]
    exact scalar_cross (t.injective.ne hcd) _ _

/-- Any binary extension degree suffices as long as each label set can be
injected separately. The two injections need not have disjoint images. -/
theorem exists_scalar_bits [Fintype B] [Fintype I] (k : ℕ) (hk : 0 < k)
    (hb : Fintype.card B ≤ 2^k) (hi : Fintype.card I ≤ 2^k)
    (hh : Fintype.card H = 2^k) : ∃ b : B × I → H → ℝ, ScalarFrame b := by
  let L := GaloisField 2 k
  let : Fintype L := Fintype.ofFinite L
  have hl : Fintype.card L = 2^k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, GaloisField.finrank 2 hk.ne']
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le (hb.trans_eq hl.symm)
  obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (hi.trans_eq hl.symm)
  exact ⟨_, scalarRows_spec t w (Fintype.equivOfCardEq (hh.trans hl.symm))⟩

/-- The dimensions of the construction: J = 2^(40j) batches and positions,
and h = 2^(46j) rows. -/
theorem exists_scalar (j : ℕ) (hj : 0 < j) (B I H : Type) [Fintype B] [Fintype I] [Fintype H]
    (hb : Fintype.card B = 2^(40*j)) (hi : Fintype.card I = 2^(40*j))
    (hh : Fintype.card H = 2^(46*j)) :
    ∃ b : B × I → H → ℝ, ScalarFrame b := by
  have h : 2^(40*j) ≤ (2:ℕ)^(46*j) := Nat.pow_le_pow_right (by decide) (by omega)
  exact exists_scalar_bits (46*j) (by positivity) (hb.trans_le h) (hi.trans_le h) hh

/-- The same real scalar columns viewed as complex Euclidean vectors. -/
def scalarColumn (b : B × I → H → ℝ) (a : B × I) : EuclideanSpace ℂ H :=
  WithLp.toLp 2 (fun x ↦ (b a x:ℂ))

lemma scalarColumn_inner (b : B × I → H → ℝ) (a g : B × I) :
    inner ℂ (scalarColumn b a) (scalarColumn b g) = ((∑ x, b a x * b g x : ℝ):ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.ofReal_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  change (b g x:ℂ) * conj (b a x:ℂ) = _
  rw [Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]

variable {b : B × I → H → ℝ}

theorem ScalarFrame.orthonormal (h : ScalarFrame b) (c : B) :
    Orthonormal ℂ (fun i ↦ scalarColumn b (c,i)) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [scalarColumn_inner]
  by_cases hij : i=j
  · simp [hij, h.unit]
  · simp [hij, h.orthogonal c i j hij]

theorem ScalarFrame.complex_cross (h : ScalarFrame b) {a g : B × I} (hag : a.1 ≠ g.1) :
    ‖inner ℂ (scalarColumn b a) (scalarColumn b g)‖ ≤ 2 / √(Fintype.card H:ℝ) := by
  rw [scalarColumn_inner, Complex.norm_real, Real.norm_eq_abs]
  exact h.cross a.1 g.1 hag a.2 g.2

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.exists_scalar
#print axioms ExplicitRIP.Frame.ScalarFrame.orthonormal
#print axioms ExplicitRIP.Frame.ScalarFrame.complex_cross
