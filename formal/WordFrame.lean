import WordFrameMask
import WordFrameMinimax

/-!
# Uniform bounded programs for both frame tables

The first minimizer and the second passing family are selected as complete
words. Both searches are independent of the queried indices. The tests
use integer arithmetic only. The real and complex inequalities follow
from the equivalence proofs in WordFrameChoice.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

open FrameSearch

variable {I : Type} {x j : I → ℕ}

theorem PT.chosenFrames (hj : PT x j) (hsize : PT x (fun i ↦ 2^(batch (j i)^100)))
    (h4 : ∀ i, 4 ≤ j i) :
    PT x (fun i ↦ Nat.pair (word (chosenFrameTables (j i)).first)
      (word (chosenFrameTables (j i)).second)) := by
  have h : Ready x j := ⟨hj,hsize,h4⟩
  exact h.selectedFirst.expr.pair h.selectedSecond.expr

theorem PB.chosenFirst (hj : PT x j) (hsize : PT x (fun i ↦ 2^(batch (j i)^100)))
    (h4 : ∀ i, 4 ≤ j i) {a : ∀ i, BatchIndex (j i)} {s : ∀ i, FirstSeed (j i)}
    (ha : PT x (fun i ↦ (a i).val)) (hs : PT x (fun i ↦ (s i).val)) :
    PB x (fun i ↦ (chosenFrameTables (j i)).first (a i,s i) = true) := by
  have h : Ready x j := ⟨hj,hsize,h4⟩
  have wa : W x a := ha
  have ws : W x s := hs
  exact (h.selectedFirst.call (wa.mk ws h.k) (PT.const x 2) h.first).bit

theorem PB.chosenSecond (hj : PT x j) (hsize : PT x (fun i ↦ 2^(batch (j i)^100)))
    (h4 : ∀ i, 4 ≤ j i) {a b : ∀ i, BatchIndex (j i)} {n : ∀ i, MaskRow (j i)}
    {s : ∀ i, SecondSeed (j i)} {t : ∀ i, BlockIndex (j i)}
    (ha : PT x (fun i ↦ (a i).val)) (hb : PT x (fun i ↦ (b i).val))
    (hn : PT x (fun i ↦ (n i).val)) (hs : PT x (fun i ↦ (s i).val))
    (ht : PT x (fun i ↦ (t i).val)) :
    PB x (fun i ↦ (chosenFrameTables (j i)).second (a i,b i) (n i) (s i,t i) = true) := by
  have h : Ready x j := ⟨hj,hsize,h4⟩
  have wa : W x a := ha
  have wb : W x b := hb
  have wn : W x n := hn
  have ws : W x s := hs
  have wt : W x t := ht
  have g := h.selectedSecond.call (wa.mk wb h.batchS.run) h.groupTable h.second
  have row := g.call wn h.rowSigns h.groupTable
  exact (row.call (ws.mk wt h.r) (PT.const x 2) h.rowSigns).bit

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PT.chosenFrames
#print axioms ExplicitRIP.Bounded.PB.chosenFirst
#print axioms ExplicitRIP.Bounded.PB.chosenSecond
