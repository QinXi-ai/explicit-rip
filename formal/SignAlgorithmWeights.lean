import SignAlgorithmCounts
import SignTestAllMasks

/-! # Combining support, lattice, mask and earlier-group multiplicities -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {I R : Type} [Fintype I] [Fintype R]

noncomputable def price (R : Type) [Fintype R] (P : Finset I) :=
  exp (-((P.card : ℝ) * Fintype.card R))

variable [DecidableEq I]

theorem prices (hi : (Fintype.card I : ℝ) ≤ exp (Fintype.card R)) :
    ∑ P : Finset I, price R P ≤ exp 1 := by
  have he : (Fintype.card I : ℝ) * exp (-(Fintype.card R : ℝ)) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact hi
  have h := Fintype.prod_add (fun _ : I ↦ exp (-(Fintype.card R : ℝ))) (fun _ ↦ (1:ℝ))
  simp only [prod_const,card_univ,one_pow,mul_one] at h
  simp only [price,← mul_neg,exp_natCast_mul]
  rw [← h]
  refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _).trans ?_
  rwa [← exp_natCast_mul,exp_le_exp]

variable [LinearOrder R]

omit [Fintype I] in
lemma assignments_card (P : Finset I) :
    (Fintype.card (Assignment R P) : ℝ) ≤ exp ((P.card : ℝ) * (65 * Fintype.card R)) := by
  unfold Assignment
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,grid_eq,Nat.cast_pow,
    exp_natCast_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (lattice_card R) _

omit [Fintype I] in
theorem assignments_price {P : Finset I} (hp : P.Nonempty) (S : Finset I)
    (M : Finset (I × I)) (l : ℕ) :
    (Fintype.card (Assignment R P) : ℝ) * (Fintype.card (Assignment R S) *
      (2 * exp (-8192 * cost R P.card S.card M.card l))) ≤
      2 * exp (-8100 * Fintype.card R) * price R P * price R S * maskWeight l M := by
  have h : 1 ≤ (P.card : ℝ) + S.card :=
    (show 1 ≤ (P.card : ℝ) by exact_mod_cast card_pos.mpr hp).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have he := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) (Fintype.card R))
  refine le_trans (mul_le_mul (assignments_card P)
    (mul_le_mul_of_nonneg_right (assignments_card S) (by positivity))
    (by positivity) (exp_pos _).le) ?_
  rw [mul_left_comm _ 2,mul_left_comm _ 2]
  simp only [price,maskWeight,prod_const,← exp_natCast_mul,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp]
  unfold cost
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (Fintype.card R)]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.prices
#print axioms ExplicitRIP.SignAlgorithm.assignments_price
