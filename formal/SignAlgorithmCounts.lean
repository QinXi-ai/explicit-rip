import SignAlgorithmNet
import SignAlgorithmMask
import SignAlgorithmGreedy

/-!
# The actual integer objective minimized at each sign choice

Every fixed bit still contributes its duplicate multiplicity. Every
mask is allowed for each support pair. Its score is insensitive to
edges outside the support rectangle, and its edge count includes them.
The same exponential estimate bounds the additional tests.
-/

open Finset ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {G N I R : Type} [Fintype G] [Fintype N] [Fintype I] [Fintype R]
variable [LinearOrder N] [LinearOrder I] [LinearOrder R]

def miss (b : Bool) : ℕ := if b then 0 else 1

abbrev Assignment (R : Type) [Fintype R] [LinearOrder R] (P : Finset I) :=
  ↥P → ↥(grid R)

def extend {P : Finset I} (u : Assignment R P) (i : I) : R → ℤ :=
  if hi : i ∈ P then (u ⟨i,hi⟩).val else fun _ ↦ 0

def gramLoss (N I R : Type) [Fintype N] [Fintype I] [Fintype R] (a : ℤ) :=
  miss (gramOK (Fintype.card N) (Fintype.card (I × R)) a)

def edgeLoss (N R : Type) [Fintype N] [Fintype R] (l p q : ℕ) (z : ℤ × ℕ) :=
  miss (crossOK (Fintype.card N) (Fintype.card R) p q z.2 l z.1)

variable (Y : G → Seeds N I R) (l : ℕ)

def gramErrors (x : Seeds N I R) :=
  ∑ z ∈ pairGrid I R, gramLoss N I R (gramInt x z)

def failuresAt (y x : Seeds N I R) (P S : Finset I) (u : Assignment R P) (v : Assignment R S)
    (M : Finset (I × I)) :=
  edgeLoss N R l P.card S.card (crossInt x y M (extend u) (extend v),M.card)

def crossErrors (y x : Seeds N I R) :=
  ∑ P : Finset I, ∑ S : Finset I, ∑ u : Assignment R P, ∑ v : Assignment R S,
    ∑ M : Finset (I × I), failuresAt l y x P S u v M

def violations (x : Seeds N I R) := gramErrors x + ∑ g, crossErrors l (Y g) x

/-- The implementation uses one lattice enumeration and two families of
histograms. The sum over sign assignments is only the reference semantics. -/
def count (b : Partial N I R) :=
  (∑ z ∈ pairGrid I R, Hist.read (gramHist b z) (gramLoss N I R)) +
  ∑ g, ∑ P : Finset I, ∑ S : Finset I, ∑ u : Assignment R P, ∑ v : Assignment R S,
    Hist.read (maskHist b (Y g) (extend u) (extend v)) (edgeLoss N R l P.card S.card)

theorem count_correct : Correct (count Y l) (violations Y l) := by
  intro b
  simp only [count,gramHist_read,maskHist_read,violations,gramErrors,crossErrors,failuresAt,
    sum_add_distrib]
  congr 1
  · exact sum_comm
  · conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun P _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    exact sum_comm

def chooseNext := search (count Y l)

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.count_correct
