import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A polynomial vanishing on the prescribed tuples

Index the coefficients in the last j variables by their exponent vectors.
Each coefficient is a univariate polynomial in the node variable. This
gives r^(j+1) free coefficients and one homogeneous condition per listed
tuple. Dividing out a common factor X - θ preserves the conditions at
all other nodes. The process terminates by a degree bound.
-/

open Finset Module Polynomial

namespace ExplicitRIP.Interpolation
noncomputable section

variable {E ι : Type} [Field E] {j r : ℕ}

/-- Evaluate the polynomial with coefficient family c at the pair (z,y). -/
def boxEval (c : (Fin j → Fin r) → E[X]) (z : E) (y : Fin j → E) : E :=
  ∑ a, (c a).eval z * ∏ i, y i ^ (a i).val

/-- All the list conditions, without counting absent tuples. -/
def Vanishes (Z : Finset ι) (γ : ι → E) (D : ι → Finset (Fin j → E))
    (c : (Fin j → Fin r) → E[X]) : Prop :=
  ∀ z ∈ Z, ∀ y ∈ D z, boxEval c (γ z) y = 0

private def conditions (Z : Finset ι) (γ : ι → E) (D : ι → Finset (Fin j → E)) (r : ℕ) :
    ((Fin j → Fin r) → degreeLT E r) →ₗ[E] ((Σ z : Z, ↥(D z.val)) → E) where
  toFun c p := boxEval (fun a ↦ (c a : E[X])) (γ p.1.val) p.2.val
  map_add' c d := by
    funext p
    simp only [boxEval, Pi.add_apply, Submodule.coe_add, eval_add, add_mul, sum_add_distrib]
  map_smul' b c := by
    funext p
    simp only [boxEval, Pi.smul_apply, Submodule.coe_smul, eval_smul, RingHom.id_apply,
      smul_eq_mul, mul_assoc, mul_sum]

private lemma coefficient_dimension (E : Type) [Field E] (j r : ℕ) :
    finrank E ((Fin j → Fin r) → degreeLT E r) = r^(j+1) := by
  let : Module.Finite E (degreeLT E r) := Module.Finite.equiv (degreeLTEquiv E r).symm
  rw [finrank_pi_fintype]
  simp only [(degreeLTEquiv E r).finrank_eq, finrank_pi, Fintype.card_fin, sum_const,
    card_univ, Fintype.card_fun, smul_eq_mul, pow_succ]

private lemma condition_dimension (E : Type) [Field E]
    (Z : Finset ι) (D : ι → Finset (Fin j → E)) :
    finrank E ((Σ z : Z, ↥(D z.val)) → E) = ∑ z ∈ Z, (D z).card := by
  rw [finrank_pi, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  exact sum_coe_sort Z (fun z ↦ (D z).card)

/-- More coefficients than conditions give a nonzero polynomial. -/
theorem exists_vanishing (Z : Finset ι) (γ : ι → E) (D : ι → Finset (Fin j → E))
    (hA : (∑ z ∈ Z, (D z).card) < r^(j+1)) :
    ∃ c : (Fin j → Fin r) → E[X], c ≠ 0 ∧
      (∀ a, (c a).natDegree ≤ r-1) ∧ Vanishes Z γ D c := by
  let L := conditions Z γ D r
  have hker : ∃ c, L c = 0 ∧ c ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective L :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [coefficient_dimension, condition_dimension] at hle
    exact hA.not_ge hle
  obtain ⟨c, hLc, hc⟩ := hker
  refine ⟨fun a ↦ (c a : E[X]), ?_, ?_, ?_⟩
  · intro h
    exact hc (funext fun a ↦ Subtype.ext (congrFun h a))
  · intro a
    by_cases ha : (c a : E[X]) = 0
    · simp [ha]
    have lt := (natDegree_lt_iff_degree_lt ha).mpr (mem_degreeLT.mp (c a).property)
    exact Nat.le_sub_one_of_lt lt
  · intro z hz y hy
    exact congrFun hLc ⟨⟨z, hz⟩, ⟨y, hy⟩⟩

/-- Divide the coefficient polynomials simultaneously. Away from θ, the
factor removed at a node is a nonzero scalar common to every term. -/
private lemma divide_at {Z : Finset ι} {γ : ι → E} {D : ι → Finset (Fin j → E)}
    {θ : E} (hθ : ∀ z ∈ Z, γ z ≠ θ) {n : ℕ} {c : (Fin j → Fin r) → E[X]}
    (hc : c ≠ 0) (hd : ∀ a, (c a).natDegree ≤ n+1) (hv : Vanishes Z γ D c)
    (hz : ∀ a, (c a).eval θ = 0) :
    ∃ q : (Fin j → Fin r) → E[X], q ≠ 0 ∧
      (∀ a, (q a).natDegree ≤ n) ∧ Vanishes Z γ D q := by
  have hdvd (a) : X - C θ ∣ c a := dvd_iff_isRoot.mpr (hz a)
  choose q hq using hdvd
  refine ⟨q, ?_, ?_, ?_⟩
  · intro he
    apply hc
    funext a
    rw [hq, he, Pi.zero_apply, mul_zero]
  · intro a
    by_cases ha : q a = 0
    · simp [ha]
    have h := hd a
    rw [hq, natDegree_mul (X_sub_C_ne_zero _) ha, natDegree_X_sub_C] at h
    omega
  · intro z hz' y hy
    have h := hv z hz' y hy
    apply (mul_eq_zero.mp (show (γ z - θ) * boxEval q (γ z) y = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hθ z hz'))
    simpa only [boxEval, hq, eval_mul, eval_sub, eval_X, eval_C, mul_assoc, mul_sum] using h

private lemma remove_common_factor {Z : Finset ι} {γ : ι → E} {D : ι → Finset (Fin j → E)}
    {θ : E} (hθ : ∀ z ∈ Z, γ z ≠ θ) {n : ℕ} {c : (Fin j → Fin r) → E[X]}
    (hc : c ≠ 0) (hd : ∀ a, (c a).natDegree ≤ n) (hv : Vanishes Z γ D c) :
    ∃ q : (Fin j → Fin r) → E[X], (∃ a, (q a).eval θ ≠ 0) ∧
      (∀ a, (q a).natDegree ≤ n) ∧ Vanishes Z γ D q := by
  induction n generalizing c with
  | zero =>
    refine ⟨c, ?_, hd, hv⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
    refine ⟨a, ?_⟩
    have h := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd a))
    intro hz
    rw [h, eval_C] at hz
    exact ha (by rw [h, hz, map_zero, Pi.zero_apply])
  | succ n ih =>
    by_cases hz : ∃ a, (c a).eval θ ≠ 0
    · exact ⟨c, hz, hd, hv⟩
    push Not at hz
    obtain ⟨q, hq, hdq, hvq⟩ := divide_at hθ hc hd hv hz
    obtain ⟨p, hp, hdp, hvp⟩ := ih hq hdq hvq
    exact ⟨p, hp, fun a ↦ (hdp a).trans (Nat.le_succ _), hvp⟩

/-- A vanishing family whose specialization at θ has a nonzero coefficient. -/
theorem exists_normalized (Z : Finset ι) (γ : ι → E) (D : ι → Finset (Fin j → E))
    (θ : E) (hθ : ∀ z ∈ Z, γ z ≠ θ) (hA : (∑ z ∈ Z, (D z).card) < r^(j+1)) :
    ∃ c : (Fin j → Fin r) → E[X], (∃ a, (c a).eval θ ≠ 0) ∧
      (∀ a, (c a).natDegree ≤ r-1) ∧ Vanishes Z γ D c := by
  obtain ⟨c, hc, hd, hv⟩ := exists_vanishing Z γ D hA
  exact remove_common_factor hθ hc hd hv

end
end ExplicitRIP.Interpolation

#print axioms ExplicitRIP.Interpolation.exists_vanishing
#print axioms ExplicitRIP.Interpolation.exists_normalized

