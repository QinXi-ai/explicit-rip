import WordFrameGram

/-! # Bounded evaluation of all the two-group mask tests -/

open Finset ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded.FrameSearch.Ready

variable {I : Type} {x j : I → ℕ} (h : Ready x j)
include h

theorem allInside {u : ∀ i, Blocks (j i)} (hu : W x u) :
    PB x (fun i ↦ ∀ k, inside (u i k)) := by
  refine every _ h.l ?_
  intro J y r hr k hk
  have hy := h.pull r hr
  exact ((hu.pull r hr).call hk hy.subBox hy.blocks).inBox hy.r hy.subBox

theorem rectangle {P S : ∀ i, Finset (SecondSeed (j i))} {M : ∀ i, Finset (PairL (j i))}
    (hP : W x P) (hS : W x S) (hM : W x M) : PB x (fun i ↦ M i ⊆ P i ×ˢ S i) := by
  refine (every (fun i (e : PairL (j i)) ↦ e ∈ M i → e.1 ∈ P i ∧ e.2 ∈ S i)
    h.pairL ?_).congr ?_
  · intro J y r hr e he
    have hy := h.pull r hr
    exact ((hM.pull r hr).mem he hy.edge).imp
      (((hP.pull r hr).mem (he.fst hy.l) hy.lmask).and
       ((hS.pull r hr).mem (he.snd hy.l) hy.lmask))
  · exact fun i ↦ ⟨fun hh e he ↦ mem_product.mpr (hh e he),
      fun hh e he ↦ mem_product.mp (hh he)⟩

theorem blockValue {s : ∀ i, GroupTable (j i)} {u : ∀ i, Blocks (j i)}
    {k : ∀ i, SecondSeed (j i)} {n : ∀ i, MaskRow (j i)}
    (hs : W x s) (hu : W x u) (hk : W x k) (hn : W x n) :
    Z x (fun i ↦ blockInt (s i) (k i) (unbox (u i (k i))) (n i)) := by
  have hz := hu.call hk h.subBox h.blocks
  have ht := hs.call hn h.rowSigns h.groupTable
  unfold blockInt
  refine hz.dot h.r h.subBox ?_
  intro J y r hr a ha
  have hy := h.pull r hr
  exact ((ht.pull r hr).call ((hk.pull r hr).mk ha hy.r) (PT.const y 2) hy.rowSigns).bit

variable {s t : ∀ i, GroupTable (j i)} {u v : ∀ i, Blocks (j i)}
  {M : ∀ i, Finset (PairL (j i))} {P S : ∀ i, Finset (SecondSeed (j i))}

theorem crossValue (hs : W x s) (ht : W x t) (hM : W x M) (hu : W x u) (hv : W x v) :
    Z x (fun i ↦ crossInt (s i) (t i) (M i) (unbox ∘ u i) (unbox ∘ v i)) := by
  unfold crossInt
  refine Z.sumSet hM _ h.pairL h.edge ?_
  intro J y r hr e he
  have hy := h.pull r hr
  have h₁ := he.fst hy.l
  have h₂ := he.snd hy.l
  refine Z.sum _ hy.rowsS.run ?_
  intro D w f hf n hn
  have hw := hy.pull f hf
  have hx := hr.pull f hf
  exact (hw.blockValue (hs.pull (r ∘ f) hx) (hu.pull (r ∘ f) hx) (h₁.pull f hf) hn).mul
    (hw.blockValue (ht.pull (r ∘ f) hx) (hv.pull (r ∘ f) hx) (h₂.pull f hf) hn)

theorem compare (hs : W x s) (ht : W x t) (hP : W x P) (hS : W x S)
    (hM : W x M) (hu : W x u) (hv : W x v) :
    PB x (fun i ↦ crossOK (Fintype.card (MaskRow (j i))) (Fintype.card (BlockIndex (j i)))
      (P i).card (S i).card (M i).card (level (j i))
      (crossInt (s i) (t i) (M i) (unbox ∘ u i) (unbox ∘ v i)) = true) := by
  simp only [crossOK,decide_eq_true_eq]
  have hE := Z.nat (hM.card h.pairL h.edge)
  have hp := Z.nat (hP.card h.l h.lmask)
  have hq := Z.nat (hS.card h.l h.lmask)
  have hr := Z.nat h.blockCard.run
  have hw := ((((Z.const x 64).mul hr).mul (Z.const x 256)).square.mul (Z.nat h.rowCard)).mul hE
  exact (h.crossValue hs ht hM hu hv).square.le
    (hw.mul (((hp.add hq).mul hr).add (hE.mul (Z.nat h.logCost))))

theorem testOne {c : ∀ i, SecondTrial (j i)} (hs : W x s) (ht : W x t) (hc : W x c) :
    PB x (fun i ↦ maskTest (level (j i)) (s i) (t i) (c i)) := by
  have h₂ := h.blocks.mul h.blocks
  have h₃ := h.edge.mul h₂
  have h₄ := h.lmask.mul h₃
  have hP := hc.fst h₄
  have hc' := hc.snd h₄
  have hS := hc'.fst h₃
  have hm := hc'.snd h₃
  have hM := hm.fst h₂
  have hd := hm.snd h₂
  have hu := hd.fst h.blocks
  have hv := hd.snd h.blocks
  exact (h.rectangle hP hS hM).imp ((h.allInside hu).imp
    ((h.allInside hv).imp (h.compare hs ht hP hS hM hu hv)))

theorem passTest {σ : ∀ i, Second (j i)} (hσ : W x σ) :
    PB x (fun i ↦ passes (level (j i)) (σ i)) := by
  unfold passes
  refine (h.allGrams hσ).and (every _ h.group ?_)
  intro J y r hr g hg
  have hy := h.pull r hr
  have hs := (hσ.pull r hr).call hg hy.groupTable hy.second
  refine every _ hy.group ?_
  intro D w f hf a ha
  have hw := hy.pull f hf
  have ht := (hσ.pull (r ∘ f) (hr.pull f hf)).call ha hw.groupTable hw.second
  refine ((hg.pull f hf).equal ha).not.imp (every _ hw.secondTrial ?_)
  intro U z v hz c hc
  exact (hw.pull v hz).testOne ((hs.pull f hf).pull v hz) (ht.pull v hz) hc

theorem selectedSecond : W x (fun i ↦ (chosenFrameTables (j i)).second) := by
  have e (i) : (chosenFrameTables (j i)).second =
      pick (passes (level (j i))) (hasSecond (j i) (h.enough i)) := by
    simp only [chosenFrameTables,dite_eq_left (h.enough i)]
  simp only [e]
  refine W.select _ _ h.second ?_
  intro J y r hr σ hσ
  exact (h.pull r hr).passTest hσ

end ExplicitRIP.Bounded.FrameSearch.Ready

#print axioms ExplicitRIP.Bounded.FrameSearch.Ready.selectedSecond
