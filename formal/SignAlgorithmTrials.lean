import SignAlgorithmWeights

/-! # Counting the actual outer loops, with no factor for full masks or full sign arrays -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

lemma exp_to_bits {n d : ℕ} (h : (n : ℝ) ≤ exp (65*d)) :
    n ≤ 2^(130*d) := by
  have hh : exp (1/2) ≤ 2 := by
    have hp := add_one_le_exp (-(1/2))
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hp
    linarith
  have he : (65:ℝ)*d = ((130*d : ℕ) : ℝ)*(1/2) := by push_cast; ring
  rw [he,exp_natCast_mul] at h
  exact_mod_cast h.trans (pow_le_pow_left₀ (exp_pos _).le hh _)

theorem prefixes_bits {X : Type} [Fintype X] [DecidableEq X] (l : List X) :
    (prefixes l).card ≤ 2^(130*Fintype.card X) := exp_to_bits (prefixes_card _)

variable {I R : Type} [Fintype I] [Fintype R] [DecidableEq I] [LinearOrder R]

lemma assignments_bits (P : Finset I) :
    Fintype.card (Assignment R P) ≤ 2^(130*Fintype.card (I × R)) := by
  apply exp_to_bits
  refine (assignments_card P).trans (exp_le_exp.mpr ?_)
  rw [Fintype.card_prod,Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ P)) (Nat.cast_nonneg _)) (by norm_num)

def trials (I R : Type) [Fintype I] [DecidableEq I] [Fintype R] [LinearOrder R] :=
  ∑ P : Finset I, ∑ S : Finset I, ∑ _ : Assignment R P, ∑ _ : Assignment R S, (1:ℕ)

theorem trials_bits :
    trials I R ≤ 2^(2*Fintype.card I + 260*Fintype.card (I × R)) := by
  simp only [trials,sum_const,card_univ,smul_eq_mul,mul_one]
  have ha (P : Finset I) := assignments_bits (R:=R) P
  refine (sum_le_sum fun P _ ↦ sum_le_sum fun S _ ↦ Nat.mul_le_mul (ha P) (ha S)).trans_eq ?_
  rw [sum_const,card_univ,smul_eq_mul,sum_const,card_univ,smul_eq_mul,Fintype.card_finset]
  simp only [← pow_add]
  congr 1
  omega

theorem mask_rows (I : Type) [Fintype I] :
    (univ : Finset (Finset I)).card = 2^Fintype.card I := by rw [card_univ,Fintype.card_finset]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.prefixes_bits
#print axioms ExplicitRIP.SignAlgorithm.assignments_bits
#print axioms ExplicitRIP.SignAlgorithm.trials_bits
#print axioms ExplicitRIP.SignAlgorithm.mask_rows
