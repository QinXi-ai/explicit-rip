import SignAlgorithmMeanPoint

/-! # Summing the objective over all supports and all earlier groups -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

lemma avg_index {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a ↦ ∑ b, f a b) = ∑ b, avg (fun a ↦ f a b) :=
  avg_sum univ fun b a ↦ f a b

variable {G N I R : Type} [Fintype G] [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R] [Nonempty N] [Nonempty I] [Nonempty R]
  {y : Seeds N I R} {l : ℕ}

theorem meanCross (hy : Bounded (seed y))
    (hi : (Fintype.card I : ℝ) ≤ exp (Fintype.card R))
    (hl : 1 + log (Fintype.card I : ℝ) ≤ l) :
    avg (fun x : Seeds N I R ↦ (crossErrors l y x : ℝ)) ≤
      2 * exp (-8100 * Fintype.card R) * exp 1 * exp 1 * exp 1 := by
  simp only [crossErrors,Nat.cast_sum,avg_index]
  have hs (P S : Finset I) :
      (∑ u : Assignment R P, ∑ v : Assignment R S, ∑ M : Finset (I × I),
        avg (fun x : Seeds N I R ↦ (failuresAt l y x P S u v M : ℝ))) ≤
      2 * exp (-8100 * Fintype.card R) * price R P * price R S * exp 1 := by
    calc
      _ = ∑ M : Finset (I × I), ∑ u : Assignment R P, ∑ v : Assignment R S,
            avg (fun x : Seeds N I R ↦ (failuresAt l y x P S u v M : ℝ)) := by
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_comm
      _ ≤ _ := by
        refine le_trans (sum_le_sum fun M _ ↦ meanPoint l hy P S M) ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_maskWeight hl) (by unfold price; positivity)
  refine le_trans (sum_le_sum fun P _ ↦ sum_le_sum fun S _ ↦ hs P S) ?_
  simp only [← sum_mul,← mul_sum]
  have hp : 0 ≤ ∑ P : Finset I, price R P := sum_nonneg fun _ _ ↦ (exp_pos _).le
  gcongr <;> exact prices hi

theorem meanAll (Y : G → Seeds N I R) (hy : ∀ g, Bounded (seed (Y g)))
    (hi : (Fintype.card I : ℝ) ≤ exp (Fintype.card R))
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    (hl : 1 + log (Fintype.card I : ℝ) ≤ l) :
    avg (fun x : Seeds N I R ↦ ∑ g, (crossErrors l (Y g) x : ℝ)) < 1/4 := by
  rw [avg_index]
  refine lt_of_le_of_lt (sum_le_sum fun g _ ↦ meanCross (hy g) hi hl) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hg (by positivity)) ?_
  rw [mul_assoc 2,mul_assoc 2,mul_assoc 2,mul_left_comm _ 2]
  simp only [← exp_add]
  have hr : (1:ℝ) ≤ Fintype.card R := by exact_mod_cast Fintype.card_pos (α:=R)
  rw [show (Fintype.card R : ℝ) + (-8100 * Fintype.card R + 1 + 1 + 1) =
    -(8099 * Fintype.card R - 3) by ring, exp_neg, ← div_eq_mul_inv,
    div_lt_iff₀ (exp_pos _)]
  linarith only [hr,add_one_le_exp (8099 * (Fintype.card R : ℝ) - 3)]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.meanCross
#print axioms ExplicitRIP.SignAlgorithm.meanAll
