import WordFieldArithmetic
import PencilAlgorithmTrace
import EntryAlgorithmMiddle

/-! # Bounded programs for relative trace sums and absolute trace tests -/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.PF

variable {I : Type} {x s n : I → ℕ} [∀ i, NeZero (s i)] {a : ∀ i, Binary.Scalar (s i)}

private lemma pow_bound (q m : ℕ) (t : Fin m) : q ^ t.val ≤ q ^ m + 1 := by
  by_cases h : q = 0
  · cases ht : t.val <;> simp [h]
  · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) t.isLt.le).trans (Nat.le_succ _)

theorem traceSum (ha : PF x a) (F : I → Type) [∀ i, Fintype (F i)]
    (hs : Degree x s) (hn : PT x n) (hk : PT x (fun i ↦ Fintype.card (F i)))
    (hpow : PT x (fun i ↦ Fintype.card (F i) ^ n i)) :
    PF x (fun i ↦ Pencils.traceSum (F i) (n i) (a i)) := by
  have hp : PF x (fun i ↦ ∑ t : Fin (n i), a i ^ (Fintype.card (F i) ^ t.val)) := by
    refine sumFin _ hs hn ?_
    intro J y r hr t ht
    have he := (hk.pull r hr).pow ht ((hpow.pull r hr).add (PT.const y 1))
      (fun j ↦ pow_bound _ _ (t j))
    exact (ha.pull r hr).pow he (hs.pull r hr)
  exact hp.congr fun i ↦ by simp only [Pencils.traceSum, ← Fin.sum_univ_eq_sum_range]

theorem traceSum₂ (ha : PF x a) (hs : Degree x s) :
    PF x (fun i ↦ Pencils.traceSum (ZMod 2) (s i) (a i)) :=
  ha.traceSum (fun _ ↦ ZMod 2) hs hs.bits
    ((PT.const x 2).congr fun _ ↦ (ZMod.card _).symm)
    (hs.size.congr fun _ ↦ by rw [ZMod.card])

theorem traceZero (ha : PF x a) (hs : Degree x s) :
    PB x (fun i ↦ Binary.traceZero (a i) = true) :=
  ((ha.traceSum₂ hs).eq (zero hs)).congr fun i ↦ by
    simp only [Pencils.traceSum, ZMod.card, Binary.traceZero, decide_eq_true_eq]

end ExplicitRIP.Bounded.PF

#print axioms ExplicitRIP.Bounded.PF.traceSum
#print axioms ExplicitRIP.Bounded.PF.traceSum₂
#print axioms ExplicitRIP.Bounded.PF.traceZero
