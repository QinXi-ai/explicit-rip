import InterpolationBox
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Specialization by base-H exponents

Substitution along a polynomial curve gives a bounded-degree polynomial
in the node variable. At the distinguished node the tuple is assumed to
have entries a^(H^i), so substitution there gives a second polynomial
in a. Its exponents are precisely the base-H encodings of the digits.
-/

open Finset Polynomial

namespace ExplicitRIP.Interpolation
noncomputable section

variable {H j m r : ℕ}

/-- Exponent after replacing the i-th variable by X^(H^i). -/
def digitCode (H : ℕ) (a : Fin j → Fin r) : ℕ := ∑ i, H^i.val * (a i).val

private lemma digitCode_succ (H : ℕ) (a : Fin (j+1) → Fin r) :
    digitCode H a = (a 0).val + H * digitCode H (fun i : Fin j ↦ a i.succ) := by
  unfold digitCode
  rw [Fin.sum_univ_succ, mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc]

theorem digitCode_lt (hrH : r ≤ H) (a : Fin j → Fin r) : digitCode H a < H^j := by
  induction j with
  | zero => simp [digitCode]
  | succ j ih =>
    let b (i : Fin j) := a i.succ
    have h0 := (a 0).isLt.trans_le hrH
    calc
      _ = (a 0).val + H * digitCode H b := digitCode_succ H a
      _ < H + H * digitCode H b := Nat.add_lt_add_right h0 _
      _ = H * (digitCode H b + 1) := by ring
      _ ≤ H * H^j := Nat.mul_le_mul_left _ (ih b)
      _ = H^(j+1) := (pow_succ' _ _).symm

/-- The last j−1 digits are determined once the first digit is read
modulo H. This also covers padding with leading zeroes. -/
theorem digitCode_injective (hrH : r ≤ H) :
    Function.Injective (digitCode (j := j) (r := r) H) := by
  induction j with
  | zero => exact fun _ _ _ ↦ funext fun i ↦ Fin.elim0 i
  | succ j ih =>
    intro a b he
    rw [digitCode_succ, digitCode_succ] at he
    have ha := (a 0).isLt.trans_le hrH
    have hb := (b 0).isLt.trans_le hrH
    have h0 : (a 0).val = (b 0).val := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        using congrArg (fun n : ℕ ↦ n % H) he
    rw [h0] at he
    have ht := ih (Nat.mul_left_cancel (Nat.zero_le _ |>.trans_lt ha) (Nat.add_left_cancel he))
    funext i
    exact Fin.cases (Fin.ext h0) (fun x ↦ congrFun ht x) i

variable {E : Type} [Field E]

/-- Substitution of the tuple of polynomials along the input curve. -/
def alongCurve (c : (Fin j → Fin r) → E[X]) (P : Fin j → E[X]) : E[X] :=
  ∑ a, c a * ∏ i, (P i)^(a i).val

theorem eval_alongCurve (c : (Fin j → Fin r) → E[X]) (P : Fin j → E[X]) (z : E) :
    (alongCurve c P).eval z = boxEval c z (fun i ↦ (P i).eval z) := by
  simp only [alongCurve, boxEval, eval_finsetSum, eval_mul, eval_prod, eval_pow]

theorem degree_alongCurve {c : (Fin j → Fin r) → E[X]} {P : Fin j → E[X]}
    (hc : ∀ a, (c a).natDegree ≤ r-1) (hp : ∀ i, (P i).natDegree ≤ 2*m) :
    (alongCurve c P).natDegree ≤ (1 + 2*m*j)*(r-1) := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  refine natDegree_mul_le.trans ?_
  calc
    _ ≤ (r-1) + ∑ _i : Fin j, (r-1)*(2*m) := by
      refine Nat.add_le_add (hc a) ((natDegree_prod_le _ _).trans ?_)
      refine sum_le_sum fun i _ ↦ natDegree_pow_le.trans ?_
      exact Nat.mul_le_mul (Nat.le_sub_one_of_lt (a i).isLt) (hp i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-- The specialization at θ, viewed as a polynomial in the input label. -/
def labelPoly (H : ℕ) (c : (Fin j → Fin r) → E[X]) (θ : E) : E[X] :=
  ∑ a, monomial (digitCode H a) ((c a).eval θ)

theorem eval_labelPoly (H : ℕ) (c : (Fin j → Fin r) → E[X]) (θ x : E) :
    (labelPoly H c θ).eval x = boxEval c θ (fun i ↦ x^(H^i.val)) := by
  simp only [labelPoly, boxEval, digitCode, eval_finsetSum, eval_monomial,
    ← pow_mul, prod_pow_eq_pow_sum]

theorem specialize (c : (Fin j → Fin r) → E[X]) (P : Fin j → E[X]) (θ x : E)
    (hspec : ∀ i, (P i).eval θ = x^(H^i.val)) :
    (alongCurve c P).eval θ = (labelPoly H c θ).eval x := by
  rw [eval_alongCurve, eval_labelPoly, funext hspec]

/-- No cancellation occurs between distinct digit vectors. -/
theorem labelPoly_coeff (hrH : r ≤ H) (c : (Fin j → Fin r) → E[X])
    (θ : E) (a : Fin j → Fin r) :
    (labelPoly H c θ).coeff (digitCode H a) = (c a).eval θ := by
  rw [labelPoly, finsetSum_coeff, sum_eq_single_of_mem a (mem_univ a)]
  · simp [coeff_monomial]
  · intro b _ hba
    have hne := (digitCode_injective (j := j) hrH).ne hba
    simp [coeff_monomial, hne.symm]

theorem labelPoly_ne_zero (hrH : r ≤ H) {c : (Fin j → Fin r) → E[X]} {θ : E}
    (hc : ∃ a, (c a).eval θ ≠ 0) : labelPoly H c θ ≠ 0 := by
  obtain ⟨a, ha⟩ := hc
  intro h
  apply ha
  rw [← labelPoly_coeff hrH c θ a, h, coeff_zero]

theorem degree_labelPoly (hrH : r ≤ H) (c : (Fin j → Fin r) → E[X]) (θ : E) :
    (labelPoly H c θ).natDegree ≤ H^j - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (digitCode_lt hrH a))

end
end ExplicitRIP.Interpolation

#print axioms ExplicitRIP.Interpolation.digitCode_lt
#print axioms ExplicitRIP.Interpolation.digitCode_injective
#print axioms ExplicitRIP.Interpolation.degree_alongCurve
#print axioms ExplicitRIP.Interpolation.specialize
#print axioms ExplicitRIP.Interpolation.labelPoly_ne_zero
#print axioms ExplicitRIP.Interpolation.degree_labelPoly

