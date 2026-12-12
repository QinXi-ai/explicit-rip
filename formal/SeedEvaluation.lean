import SignMoment
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Small parity biases from polynomial evaluations

For a nonempty set S of at most d distinct points, the sum of evaluations
on S maps the d coefficients onto the field. A single Lagrange basis
polynomial suffices to see this. Composing with any nonzero binary
functional therefore gives a nonzero test of the coefficients.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

variable {G E F : Type*} {d : ℕ} {M β : ℝ}

private lemma bit_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

private lemma bit_sign_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [h, ZMod.val_one]

private lemma bit_sign_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ S, f i).val = ∏ i ∈ S, (-1 : ℝ) ^ (f i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, bit_sign_add, ih]

section Evaluation
variable [Field F]

/-- A degree below d suffices to prescribe the sum of evaluations on S. -/
theorem seed_eval_sum_surjective {S : Finset F} (hne : S.Nonempty) (hd : S.card ≤ d) :
    Function.Surjective (fun c : Fin d → F ↦ ∑ i ∈ S, ∑ k : Fin d, c k * i ^ k.val) := by
  classical
  open Polynomial in
    intro y
    have hpos := hne.card_pos
    obtain ⟨a, ha⟩ := hne
    let p : F[X] := ∏ j ∈ S.erase a, (X - C j)
    have hp : p.natDegree < d := by
      unfold p
      rw [natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem ha]
      omega
    have hpa : p.eval a ≠ 0 := by
      simp only [p, eval_prod, eval_sub, eval_X, eval_C, prod_ne_zero_iff]
      exact fun j hj ↦ sub_ne_zero.mpr (mem_erase.mp hj).1.symm
    let q := C (y / p.eval a) * p
    have hq : q.natDegree < d := (natDegree_C_mul_le _ _).trans_lt hp
    refine ⟨fun k ↦ q.coeff k.val, ?_⟩
    calc
      _ = ∑ i ∈ S, q.eval i := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [eval_eq_sum_range' hq]
        exact Fin.sum_univ_eq_sum_range (fun k ↦ q.coeff k * i ^ k) d
      _ = q.eval a := by
        refine sum_eq_single_of_mem a ha fun i hi hia ↦ ?_
        have hz : p.eval i = 0 := by
          simp only [p, eval_prod, eval_sub, eval_X, eval_C]
          exact prod_eq_zero (mem_erase.mpr ⟨hia, hi⟩) (sub_self i)
        simp only [q, eval_mul, hz, mul_zero]
      _ = y := by simp only [q, eval_mul, eval_C, div_mul_cancel₀ _ hpa]

variable [Module (ZMod 2) F]

/-- Each coordinate uses a fixed binary functional after polynomial evaluation. -/
def seedSigns (σ : G → Fin d → F) (φ : F →ₗ[ZMod 2] ZMod 2) (x : G) (i : F) : ℝ :=
  (-1 : ℝ) ^ (φ (∑ k : Fin d, σ x k * i ^ k.val)).val

@[simp] theorem seedSigns_sq (σ : G → Fin d → F) (φ : F →ₗ[ZMod 2] ZMod 2) (x : G) (i : F) :
    (seedSigns σ φ x i) ^ 2 = 1 := by
  unfold seedSigns
  rw [← pow_mul, mul_comm, pow_mul]
  simp

/-- The binary test of the coefficients associated to a set of signs. -/
def seedParity (φ : F →ₗ[ZMod 2] ZMod 2) (S : Finset F) :
    (Fin d → F) →ₗ[ZMod 2] ZMod 2 where
  toFun c := φ (∑ i ∈ S, ∑ k : Fin d, c k * i ^ k.val)
  map_add' c c' := by simp only [Pi.add_apply, add_mul, sum_add_distrib, map_add]
  map_smul' a c := by rcases bit_cases a with rfl | rfl <;> simp

theorem seedParity_ne_zero {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0)
    {S : Finset F} (hne : S.Nonempty) (hd : S.card ≤ d) :
    seedParity (d := d) φ S ≠ 0 := by
  intro h
  apply hφ
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨c, rfl⟩ := seed_eval_sum_surjective hne hd y
  exact DFunLike.congr_fun h c

theorem prod_seedSigns (σ : G → Fin d → F) (φ : F →ₗ[ZMod 2] ZMod 2)
    (x : G) (S : Finset F) :
    ∏ i ∈ S, seedSigns σ φ x i = (-1 : ℝ) ^ (seedParity φ S (σ x)).val := by
  change _ = (-1 : ℝ) ^ (φ (∑ i ∈ S, ∑ k : Fin d, σ x k * i ^ k.val)).val
  rw [map_sum, bit_sign_sum]
  rfl

end Evaluation

variable [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]
variable [AddCommGroup E] [Module (ZMod 2) E]

/-- Every nonzero binary linear test of the output is biased by at most β
on each affine source of cardinality at least M. -/
def LinearBias (f : G → E) (M β : ℝ) : Prop :=
  ∀ (H : Submodule (ZMod 2) G) (v : G), M ≤ (pts H).card →
    ∀ ℓ : E →ₗ[ZMod 2] ZMod 2, ℓ ≠ 0 →
      |∑ x ∈ pts H + {v}, (-1 : ℝ) ^ (ℓ (f x)).val| ≤ β * (pts H).card

/-- A linear surjection preserves the same bound on every affine source. -/
theorem LinearBias.comp_surjective {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    {f : G → E} (hf : LinearBias f M β) {π : E →ₗ[ZMod 2] U} (hπ : Function.Surjective π) :
    LinearBias (π ∘ f) M β := by
  intro H v hH ℓ hℓ
  refine hf H v hH (ℓ.comp π) ?_
  intro h
  apply hℓ
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := hπ y
  exact DFunLike.congr_fun h z

variable [Field F] [Module (ZMod 2) F]

private def mulTest (τ : F →ₗ[ZMod 2] ZMod 2) (c : F) : F →ₗ[ZMod 2] ZMod 2 where
  toFun x := τ (c * x)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' a x := by rcases bit_cases a with rfl | rfl <;> simp

/-- Trace duality works with any nonzero binary functional τ. Multiplication
by a nonzero element is onto, so the pairing (c, x) ↦ τ (c * x) separates
points and identifies the field with its binary dual. -/
theorem exists_mul_test [Finite F]
    {τ ℓ : F →ₗ[ZMod 2] ZMod 2} (hτ : τ ≠ 0) (hℓ : ℓ ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∀ x, ℓ x = τ (c * x) := by
  have hinj : Function.Injective (mulTest τ) := by
    intro c d hcd
    by_contra h
    apply hτ
    refine LinearMap.ext fun y ↦ ?_
    have hz (x : F) : τ ((c - d) * x) = 0 := by
      rw [sub_mul, map_sub, sub_eq_zero]
      exact DFunLike.congr_fun hcd x
    simpa only [LinearMap.zero_apply, mul_div_cancel₀ _ (sub_ne_zero.mpr h)]
      using hz (y / (c - d))
  have hsurj : Function.Surjective (mulTest τ) :=
    hinj.surjective_of_finite (Module.finBasis (ZMod 2) F).toDualEquiv.toEquiv
  obtain ⟨c, rfl⟩ := hsurj ℓ
  exact ⟨c, fun hc ↦ hℓ (LinearMap.ext fun x ↦ by simp [mulTest, hc]), fun _ ↦ rfl⟩

/-- For a field output, testing the nonzero multiples of a single character
as in the cubic bias estimate suffices for all binary linear tests. -/
theorem LinearBias.of_mul_tests [Finite F]
    {f : G → F} {τ : F →ₗ[ZMod 2] ZMod 2} (hτ : τ ≠ 0)
    (hb : ∀ (H : Submodule (ZMod 2) G) (v : G), M ≤ (pts H).card →
      ∀ c : F, c ≠ 0 →
        |∑ x ∈ pts H + {v}, (-1 : ℝ) ^ (τ (c * f x)).val| ≤ β * (pts H).card) :
    LinearBias f M β := by
  intro H v hH ℓ hℓ
  obtain ⟨c, hc, heq⟩ := exists_mul_test hτ hℓ
  simp only [heq]
  exact hb H v hH c hc

/-- The polynomial construction transfers linear bias to all nonempty
parities of at most d signs, without any loss in the bias parameter. -/
theorem LinearBias.seedSigns {σ : G → Fin d → F} (hσ : LinearBias σ M β)
    {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    SignBias (seedSigns σ φ) d M β := by
  intro H v hH S hne hd
  simp only [prod_seedSigns]
  exact hσ H v hH (seedParity φ S) (seedParity_ne_zero hφ hne hd)

section Coordinates
variable [Module.Finite (ZMod 2) F]

/-- The first coordinate in a fixed binary basis is one possible choice of φ. -/
def seedBit (F : Type*) [Field F] [Module (ZMod 2) F] [Module.Finite (ZMod 2) F] :
    F →ₗ[ZMod 2] ZMod 2 :=
  (Module.finBasis (ZMod 2) F).coord ⟨0, Module.finrank_pos⟩

theorem seedBit_ne_zero : seedBit F ≠ 0 := by
  intro h
  have hc := DFunLike.congr_fun h ((Module.finBasis (ZMod 2) F) ⟨0, Module.finrank_pos⟩)
  simp [seedBit, Module.Basis.coord_apply] at hc

private lemma seed_finrank (hd : d * Module.finrank (ZMod 2) F ≤ Module.finrank (ZMod 2) E) :
    Module.finrank (ZMod 2) (Fin d → F) ≤ Module.finrank (ZMod 2) E := by
  rw [Module.finrank_pi_fintype]
  simpa using hd

variable [Module.Finite (ZMod 2) E]

/-- In fixed binary bases, take the first d · dim F output coordinates
and read them as the d polynomial coefficients. -/
def seedProjection (hd : d * Module.finrank (ZMod 2) F ≤ Module.finrank (ZMod 2) E) :
    E →ₗ[ZMod 2] (Fin d → F) :=
  let e := (Module.finBasis (ZMod 2) E).equivFun
  let c := (Module.finBasis (ZMod 2) (Fin d → F)).equivFun
  let π := LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE (seed_finrank hd))
  c.symm.toLinearMap.comp (π.comp e.toLinearMap)

theorem seedProjection_surjective
    (hd : d * Module.finrank (ZMod 2) F ≤ Module.finrank (ZMod 2) E) :
    Function.Surjective (seedProjection hd) := by
  let e := (Module.finBasis (ZMod 2) E).equivFun
  let c := (Module.finBasis (ZMod 2) (Fin d → F)).equivFun
  have hπ := LinearMap.funLeft_surjective_of_injective (ZMod 2) (ZMod 2) _
    (Fin.castLE_injective (seed_finrank hd))
  exact c.symm.surjective.comp (hπ.comp e.surjective)

/-- The bit budget alone suffices to feed a biased output into the sign construction. -/
theorem LinearBias.projected_seedSigns {f : G → E} (hf : LinearBias f M β)
    (hd : d * Module.finrank (ZMod 2) F ≤ Module.finrank (ZMod 2) E)
    {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    SignBias (Walsh.seedSigns (seedProjection hd ∘ f) φ) d M β :=
  (hf.comp_surjective (seedProjection_surjective hd)).seedSigns hφ

/-- For s = 112, the output length 3ν ≥ 2 · 3200 · dim F gives enough
bits to use 224 coefficients. The least-odd-integer convention is immaterial here. -/
theorem seed_budget_224 {m ν : ℕ} (hν : 2 * (3200 * m) ≤ 3 * ν) : 224 * m ≤ ν := by
  omega

end Coordinates

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.seed_eval_sum_surjective
#print axioms ExplicitRIP.Walsh.seedSigns_sq
#print axioms ExplicitRIP.Walsh.seedParity_ne_zero
#print axioms ExplicitRIP.Walsh.prod_seedSigns
#print axioms ExplicitRIP.Walsh.LinearBias.comp_surjective
#print axioms ExplicitRIP.Walsh.exists_mul_test
#print axioms ExplicitRIP.Walsh.LinearBias.of_mul_tests
#print axioms ExplicitRIP.Walsh.LinearBias.seedSigns
#print axioms ExplicitRIP.Walsh.seedBit_ne_zero
#print axioms ExplicitRIP.Walsh.seedProjection_surjective
#print axioms ExplicitRIP.Walsh.LinearBias.projected_seedSigns
#print axioms ExplicitRIP.Walsh.seed_budget_224

