import SignAlgorithmConvolve
import SignAlgorithmGram

/-! # Shift by both possible signs, then square and convolve row scores -/

open Finset

namespace ExplicitRIP.SignAlgorithm

variable {I R N : Type} [LinearOrder I] [LinearOrder R] [LinearOrder N]
variable [Fintype I] [Fintype R] [Fintype N]

abbrev Seeds (N I R : Type) := N → I × R → Bool
abbrev Partial (N I R : Type) := N → I × R → Option Bool

def fill (b : Partial N I R) (x : Seeds N I R) : Seeds N I R :=
  fun n i ↦ (b n i).getD (x n i)

lemma ordered_nodup (X : Type) [Fintype X] [LinearOrder X] : (indices X).Nodup :=
  sort_nodup _ _

lemma ordered_univ (X : Type) [Fintype X] [LinearOrder X] : (indices X).toFinset = univ := by
  ext x
  simp

def linear (b : I × R → Option Bool) (z : I × R → ℤ) :=
  Hist.combine (fun i ↦ Hist.pack univ (fun s ↦ sgn ((b i).getD s) * z i) (fun _ ↦ 1))
    (indices I ×ˢ indices R)

lemma linear_read (b : I × R → Option Bool) (z : I × R → ℤ) (f : ℤ → ℕ) :
    Hist.read (linear b z) f = ∑ x : I × R → Bool, f (dot z (fun i ↦ (b i).getD (x i))) := by
  apply Hist.read_combine _ (fun i s ↦ sgn ((b i).getD s) * z i)
  · intro i g
    simp [Hist.read_pack]
  · exact List.Nodup.product (ordered_nodup I) (ordered_nodup R)
  · ext ⟨i,r⟩
    simp [List.mem_product]

def gramHist (b : Partial N I R) (z : I × R → ℤ) :=
  Hist.push (fun a ↦ a - (Fintype.card N : ℤ) * ∑ i, z i ^ 2)
    (Hist.combine (fun n ↦ Hist.push (fun t ↦ t^2) (linear (b n) z)) (indices N))

theorem gramHist_read (b : Partial N I R) (z : I × R → ℤ) (f : ℤ → ℕ) :
    Hist.read (gramHist b z) f = ∑ x : Seeds N I R, f (gramInt (fill b x) z) := by
  rw [gramHist,Hist.read_push]
  apply Hist.read_combine _ (fun n (s : I × R → Bool) ↦ (dot z (fun i ↦ (b n i).getD (s i)))^2)
    _ _ (ordered_nodup N) (ordered_univ N)
  intro n g
  rw [Hist.read_push,linear_read]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.linear_read
#print axioms ExplicitRIP.SignAlgorithm.gramHist_read
