import SignAlgorithmTrials
import SignAlgorithmMaskSize

/-! # A bit-length bound for the integer objective supplied to the greedy recursion -/

open Finset ExplicitRIP.SignAlgorithm.Hist

namespace ExplicitRIP.SignAlgorithm

lemma read_miss_le {A : Type} (h : Table A) (f : A → Bool) :
    read h (fun x ↦ miss (f x)) ≤ mass h := by
  rw [mass_eq,Hist.read]
  refine sum_le_sum fun p _ ↦ ?_
  cases f p.1 <;> simp [miss]

variable {G N I R : Type} [Fintype G] [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R]
  (Y : G → Seeds N I R) (l : ℕ) (b : Partial N I R)

theorem count_bound :
    count Y l b ≤ (pairGrid I R).card * 2^(Fintype.card N * Fintype.card (I × R)) +
      Fintype.card G * (trials I R *
        2^(Fintype.card N * Fintype.card (I × R) + Fintype.card I ^ 2)) := by
  rw [count]
  apply Nat.add_le_add
  · have h (z) (hz : z ∈ pairGrid I R) :
        read (gramHist b z) (gramLoss N I R) ≤ 2^(Fintype.card N * Fintype.card (I × R)) :=
      (read_miss_le _ (gramOK _ _)).trans_eq (gramHist_size b hz).multiplicity
    exact (sum_le_sum h).trans_eq (by rw [sum_const,smul_eq_mul])
  · rw [← card_univ (α:=G),← smul_eq_mul,← sum_const]
    refine sum_le_sum fun g _ ↦ ?_
    simp only [trials,sum_mul,one_mul]
    refine sum_le_sum fun P _ ↦ sum_le_sum fun S _ ↦ sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ ?_
    exact (read_miss_le _ (fun z : ℤ × ℕ ↦
      crossOK (Fintype.card N) (Fintype.card R) P.card S.card z.2 l z.1)).trans_eq
        (maskHist_size b (Y g) u v).multiplicity

def countBits (g n l r : ℕ) := g + (2*l + 260*(l*r)) + (n*(l*r) + l^2) + 2

private lemma two_powers {a b c : ℕ} (hab : a ≤ b) (hbc : b+1 < c) :
    (2:ℕ)^a + 2^b < 2^c := by
  refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hab) _) ?_
  rw [← two_mul,← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) hbc

theorem count_bits :
    count Y l b < 2^(countBits (Fintype.card G) (Fintype.card N)
      (Fintype.card I) (Fintype.card R)) := by
  have hp : (pairGrid I R).card ≤ 2^(130 * Fintype.card (I × R)) := prefixes_bits _
  have hg : Fintype.card G ≤ 2^Fintype.card G := Nat.lt_two_pow_self.le
  refine lt_of_le_of_lt ((count_bound Y l b).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ hp)
      (Nat.mul_le_mul hg (Nat.mul_le_mul_right _ trials_bits)))) ?_
  rw [← pow_add,← pow_add,← pow_add]
  simp only [Fintype.card_prod,countBits]
  apply two_powers <;> omega

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.count_bound
#print axioms ExplicitRIP.SignAlgorithm.count_bits
