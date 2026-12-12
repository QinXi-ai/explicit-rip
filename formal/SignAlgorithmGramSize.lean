import SignAlgorithmIntSize
import SignAlgorithmNet

/-! # Explicit bounds for the Gram score, bin count and multiplicities -/

open Finset ExplicitRIP.SignAlgorithm.Hist ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

lemma coordinate_bound {X : Type} [Fintype X] [DecidableEq X]
    {z : X → ℤ} (hz : z ∈ lattice X) (i : X) :
    (z i).natAbs ≤ 8 * Fintype.card X := by
  have hw := (mem_window _ _).mp (Fintype.mem_piFinset.mp (mem_filter.mp hz).1 i)
  omega

lemma lattice_sq_bound {X : Type} [Fintype X] [DecidableEq X]
    {z : X → ℤ} (hz : z ∈ lattice X) :
    (∑ i, z i ^ 2).natAbs ≤ 64 * Fintype.card X := by
  have hh : (∑ i, z i^2) ≤ (64 : ℤ) * Fintype.card X := by
    exact_mod_cast mem_lattice.mp hz
  have hn : 0 ≤ ∑ i, z i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  omega

def gramSpan (n m : ℕ) := n * (m*(8*m))^2 + n * (64*m)

variable {N I R : Type} [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R]

theorem gramHist_size (b : Partial N I R) {z : I × R → ℤ} (hz : z ∈ pairGrid I R) :
    IntSize (gramHist b z)
      (gramSpan (Fintype.card N) (Fintype.card (I × R)))
      (Fintype.card N * Fintype.card (I × R)) := by
  rw [pairGrid_eq] at hz
  have h (n : N) :=
    (linear_size (b n) (coordinate_bound hz)).map
      (k:=(Fintype.card (I × R)*(8*Fintype.card (I × R)))^2)
      (fun a ↦ a^2) (fun a ha ↦ by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left ha _)
  have hu := int_combine h (indices N)
  rw [indices_length,mul_comm (Fintype.card (I × R)) (Fintype.card N)] at hu
  refine hu.map _ ?_
  intro a ha
  refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add ha ?_)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (lattice_sq_bound hz)

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.coordinate_bound
#print axioms ExplicitRIP.SignAlgorithm.gramHist_size
