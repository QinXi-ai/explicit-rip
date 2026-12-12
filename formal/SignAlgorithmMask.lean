import SignAlgorithmRows

/-!
# A two-index convolution over mask rows

The first coordinate is the integer linear score, the second the edge
count. Only one row of the mask is enumerated at a time. A smaller
support is handled by zero padding the two vector assignments.
-/

open Finset ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {I R N : Type} [Fintype I] [Fintype R] [Fintype N]
  [LinearOrder I] [LinearOrder R] [LinearOrder N]
variable (b : Partial N I R) (t : Seeds N I R) (u v : I → R → ℤ)

def rowHist (i : I) : Hist.Table (ℤ × ℕ) :=
  Hist.branches univ fun A : Finset I ↦ Hist.push (fun a ↦ (a,A.card))
    (linear (fun x ↦ b x.1 (i,x.2)) (weight t A (u i) v))

def rowValue (i : I) (w : Choice N I R) : ℤ × ℕ :=
  (dot (weight t w.1 (u i) v) (fun x ↦ (b x.1 (i,x.2)).getD (w.2 x)),w.1.card)

omit [LinearOrder I] in
lemma rowHist_read (i : I) (f : ℤ × ℕ → ℕ) :
    Hist.read (rowHist b t u v i) f = ∑ w : Choice N I R, f (rowValue b t u v i w) := by
  simp only [rowHist,Hist.read_branches,Hist.read_push,linear_read,Fintype.sum_prod_type,rowValue]

def maskHist := Hist.combine (rowHist b t u v) (indices I)

omit [LinearOrder R] [LinearOrder N] in
lemma sum_rowValue (x : Seeds N I R) (M : Finset (I × I)) :
    (∑ i, rowValue b t u v i ((unpack N I R).symm (x,M) i)) =
      (crossInt (fill b x) t M u v,M.card) := by
  apply Prod.ext
  · rw [Prod.fst_sum,crossInt_rows]
    rfl
  · rw [Prod.snd_sum]
    exact count_rows M

theorem maskHist_read (f : ℤ × ℕ → ℕ) :
    Hist.read (maskHist b t u v) f =
      ∑ x : Seeds N I R, ∑ M : Finset (I × I), f (crossInt (fill b x) t M u v,M.card) := by
  rw [maskHist,Hist.read_combine _ _ (rowHist_read b t u v) _ (ordered_nodup I) (ordered_univ I),
    ← Equiv.sum_comp (unpack N I R).symm,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun M _ ↦ congrArg f (sum_rowValue b t u v x M)

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.rowHist_read
#print axioms ExplicitRIP.SignAlgorithm.sum_rowValue
#print axioms ExplicitRIP.SignAlgorithm.maskHist_read
