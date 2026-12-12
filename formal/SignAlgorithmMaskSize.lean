import SignAlgorithmPairSize
import SignAlgorithmGramSize
import SignAlgorithmCounts

/-! # Explicit polynomial scores and multiplicity lengths for the mask convolution -/

open Finset ExplicitRIP.SignAlgorithm.Hist

namespace ExplicitRIP.SignAlgorithm

def weightSpan (l r : ℕ) := 8*r * (l * (r * (8*r)))
def rowSpan (n l r : ℕ) := n*r * weightSpan l r
def maskSpan (n l r : ℕ) := l * rowSpan n l r

variable {N I R : Type} [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R]
  {P S : Finset I}

omit [Fintype I] in
lemma extend_bound (u : Assignment R P) (i : I) (k : R) :
    (extend u i k).natAbs ≤ 8 * Fintype.card R := by
  unfold extend
  split
  · next h => exact coordinate_bound ((grid_eq R).subset (u ⟨i,h⟩).property) k
  · simp

omit [Fintype I] in
lemma block_bound (v : Assignment R S) (t : Seeds N I R) (j : I) (n : N) :
    (blockInt t j (extend v j) n).natAbs ≤ Fintype.card R * (8*Fintype.card R) := by
  rw [blockInt,dot]
  refine (Int.natAbs_sum_le _ _).trans ?_
  have h (k : R) :
      (sgn (t n (j,k)) * extend v j k).natAbs ≤ 8 * Fintype.card R := by
    cases t n (j,k) <;> simpa [sgn] using extend_bound v j k
  simpa using sum_le_sum (s:=univ) fun k _ ↦ h k

lemma weight_bound (t : Seeds N I R) (u : Assignment R P) (v : Assignment R S)
    (i : I) (A : Finset I) (x : N × R) :
    (weight t A (extend u i) (extend v) x).natAbs ≤ weightSpan (Fintype.card I) (Fintype.card R) := by
  rw [weight,Int.natAbs_mul]
  refine Nat.mul_le_mul (extend_bound u i _) ((Int.natAbs_sum_le _ _).trans ?_)
  refine (sum_le_sum (s:=A) fun j _ ↦ block_bound v t j x.1).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

variable [Fintype N] [LinearOrder N] (b : Partial N I R) (t : Seeds N I R)
  (u : Assignment R P) (v : Assignment R S)

theorem rowHist_size (i : I) :
    PairSize (rowHist b t (extend u) (extend v) i)
      (rowSpan (Fintype.card N) (Fintype.card I) (Fintype.card R))
      (Fintype.card I) (Fintype.card I + Fintype.card N * Fintype.card R) := by
  refine pair_rows fun A ↦ ?_
  simpa only [rowSpan,Fintype.card_prod] using
    linear_size (fun x : N × R ↦ b x.1 (i,x.2)) (weight_bound t u v i A)

theorem maskHist_size :
    PairSize (maskHist b t (extend u) (extend v))
      (maskSpan (Fintype.card N) (Fintype.card I) (Fintype.card R))
      (Fintype.card I ^ 2)
      (Fintype.card N * Fintype.card (I × R) + Fintype.card I ^ 2) := by
  have h := pair_combine (rowHist_size b t u v) (indices I)
  rw [indices_length,add_mul,mul_right_comm (Fintype.card N),mul_assoc (Fintype.card N),
    add_comm (Fintype.card I * Fintype.card I)] at h
  rw [sq,Fintype.card_prod]
  exact h

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.weight_bound
#print axioms ExplicitRIP.SignAlgorithm.rowHist_size
#print axioms ExplicitRIP.SignAlgorithm.maskHist_size
