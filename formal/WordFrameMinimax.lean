import WordFrameWalsh

/-! # Evaluating the first-stage minimax tests by bounded loops -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded.FrameSearch

variable {I : Type} {x j : I → ℕ}

namespace Ready

variable (h : Ready x j)
include h

theorem score {σ : ∀ i, First (j i)} {S : ∀ i, Finset (FirstSeed (j i))}
    {s : ∀ i, FirstSeed (j i) → Bool} {q : ∀ i, BatchIndex (j i) × FirstSeed (j i)}
    (hσ : W x σ) (hS : W x S) (hs : W x s) (hq : W x q) :
    PT x (fun i ↦ squareScore (walshInt (walshLabel (j i))) (σ i) (S i) (s i) (q i)) := by
  unfold squareScore
  refine (Z.natAbs ?_).pow_const 2
  unfold listScore
  refine Z.sumSet hS _ h.k h.kmask ?_
  intro J y r hr a ha
  have hy := h.pull r hr
  have hq' := hq.pull r hr
  have ht := (hs.pull r hr).call ha (PT.const y 2) hy.kmask
  have hb := (hσ.pull r hr).call ((hq'.fst hy.k).mk ha hy.k) (PT.const y 2) hy.first
  exact (Z.sign ht.bit).mul ((Z.sign hb.bit).mul (hy.walsh ha (hq'.snd hy.k)))

theorem numerator {σ : ∀ i, First (j i)} {c : ∀ i, FirstTrial (j i)}
    (hσ : W x σ) (hc : W x c) :
    PT x (fun i ↦ num (walshLabel (j i)) (σ i) (c i)) := by
  have hd := hc.fst (h.kmask.mul h.kmask)
  have ht := hc.snd (h.kmask.mul h.kmask)
  have hS := ht.fst h.kmask
  have hs := ht.snd h.kmask
  have hK : PT x (fun i ↦ Fintype.card (FirstSeed (j i))) :=
    h.k.congr fun i ↦ (Fintype.card_fin _).symm
  unfold num
  refine ((hd.card h.kl h.first).le hK).ite (hd.sum _ h.kl h.first ?_) (PT.const x 0)
  intro J y r hr q hq
  exact (h.pull r hr).score (hσ.pull r hr) (hS.pull r hr) (hs.pull r hr) hq

theorem denominator {c : ∀ i, FirstTrial (j i)} (hc : W x c) :
    PT x (fun i ↦ den (c i)) := by
  have hS := ((hc.snd (h.kmask.mul h.kmask)).fst h.kmask).card h.k h.kmask
  exact hS.add (hS.eq (PT.const x 0)).test

theorem minimax {σ : ∀ i, First (j i)} (hσ : W x σ) :
    PB x (fun i ↦ best (walshLabel (j i)) (σ i)) := by
  unfold best
  refine every _ h.first ?_
  intro J y r hr τ hτ
  have hy := h.pull r hr
  refine every _ hy.firstTrial ?_
  intro M z t ht c hc
  have hz := hy.pull t ht
  have hτ' := hτ.pull t ht
  have hσ' := (hσ.pull r hr).pull t ht
  have hn := hz.numerator hσ' hc
  have hd := hz.denominator hc
  refine someWord _ hz.firstTrial ?_
  intro N w u hu d hb
  have hw := hz.pull u hu
  exact ((hn.pull u hu).mul (hw.denominator hb)).le
    ((hw.numerator (hτ'.pull u hu) hb).mul (hd.pull u hu))

theorem selectedFirst : W x (fun i ↦ (chosenFrameTables (j i)).first) := by
  refine W.select (fun i ↦ best (A:=BatchIndex (j i)) (walshLabel (j i)))
    (fun _ ↦ exists_best _) h.first ?_
  intro J y r hr σ hσ
  exact (h.pull r hr).minimax hσ

end Ready
end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.Ready.selectedFirst
