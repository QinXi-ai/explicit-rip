import WordAtomBlocks

/-! # A bounded program for the modulation sign -/

open ExplicitRIP.Geometry ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.AtomWord

variable {I : Type} {x n r l : I → ℕ} [∀ i, NeZero (l i)]
  {u z : ∀ i, Binary.Scalar (l i)}

theorem pairingVal (hl : Degree x l) (hz : PF x z) (hu : PF x u) :
    PT x (fun i ↦ (Binary.pairing (l i) (z i) (u i)).val) := by
  have h₁ : Degree x (fun _ ↦ 1) := ⟨PT.const x 1, PT.const x 2⟩
  let bits := fun i (t : Fin (l i)) (_ : Fin 1) ↦
    Binary.asBits _ (z i) t * Binary.asBits _ (u i) t
  have hs : PW x (fun i ↦ ∑ t, bits i t) := by
    refine PW.sumFin bits h₁ hl.bits ?_
    intro J y b hb t ht
    have L := hl.pull b hb
    have hz' := (hz.pull b hb).word.digit (t := t) ht L
    have hu' := (hu.pull b hb).word.digit (t := t) ht L
    refine PW.vector _ (h₁.pull b hb) ?_
    intro K w c hc _ _
    exact (((hz'.mul hu').mod (PT.const y 2)).pull c hc).congr fun _ ↦
      (ZMod.val_mul _ _).symm
  refine (hs.digit (t := fun _ ↦ (0 : Fin 1)) (PT.const x 0) h₁).congr ?_
  intro i
  rw [Finset.sum_apply (M := fun _ : Fin 1 ↦ ZMod 2)]
  rfl

theorem readBlock (hl : Degree x l) (hc : Degree x (fun i ↦ Binary.cubicDegree (l i)))
    {a : ∀ i, Binary.Scalar (Binary.cubicDegree (l i))} (ha : PF x a)
    {t : I → Fin 224} (ht : PT x (fun i ↦ (t i).val)) :
    PF x (fun i ↦ Binary.readBlocks (Binary.room (l i)) (a i) (t i)) := by
  refine PW.vector (fun i ↦ Binary.asBits _ (Binary.readBlocks (Binary.room (l i))
    (a i) (t i))) hl ?_
  intro J y b hb v hv
  exact (ha.pull b hb).word.digit
    (t := fun j ↦ Fin.castLE (Binary.room (l (b j))) (finProdFinEquiv (t (b j),v j)))
    (hv.add ((hl.bits.pull b hb).mul (ht.pull b hb))) (hc.pull b hb)

variable [∀ i, NeZero (n i)] {w : ∀ i, Free (Binary.Scalar (n i)) (r i)}

omit [∀ i, NeZero (l i)] in
theorem poly (hn : Degree x n) (hr : PT x r)
    (hc : Degree x (fun i ↦ Binary.cubicDegree (l i)))
    (h : ∀ i, n i*r i + n i*r i = 6400*l i)
    (ha : ReadVec x (fun i ↦ (w i).1)) (hb : ReadVec x (fun i ↦ (w i).2)) :
    PF x (fun i ↦ Binary.poly3 (Binary.intoTriple (h i) (w i))) := by
  have A := triple hn hr hc h (w := w) ha hb 0
  have B := triple hn hr hc h (w := w) ha hb 1
  have C := triple hn hr hc h (w := w) ha hb 2
  have ABC := (A.mul B hc).mul C hc
  have h₁ := ABC.add (A.pow (PT.const x 17) hc) hc
  have h₂ := h₁.add (B.pow (PT.const x 9) hc) hc
  exact h₂.add (C.pow (PT.const x 5) hc) hc

theorem parityVal (hn : Degree x n) (hr : PT x r) (hl : Degree x l)
    (hc : Degree x (fun i ↦ Binary.cubicDegree (l i)))
    (h : ∀ i, n i*r i + n i*r i = 6400*l i)
    (ha : ReadVec x (fun i ↦ (w i).1)) (hb : ReadVec x (fun i ↦ (w i).2))
    (hu : PF x u) :
    PT x (fun i ↦ (Binary.parity (h i) (w i) (u i)).val) := by
  have hpoly := poly hn hr hc h (w := w) ha hb
  have hs : PF x (fun i ↦ ∑ t : Fin 224, Binary.coefficients (h i) (w i) t * u i ^ t.val) := by
    refine PF.sumFin _ hl (PT.const x 224) ?_
    intro J y b hby t ht
    have L := hl.pull b hby
    have ht' := readBlock L (hc.pull b hby) (hpoly.pull b hby) (t := t) ht
    exact ht'.mul ((hu.pull b hby).pow ht L) L
  exact hs.word.digit (t := fun i ↦ ⟨0,NeZero.pos (l i)⟩) (PT.const x 0) hl

theorem modulation (hn : Degree x n) (hr : PT x r) (hl : Degree x l)
    (hc : Degree x (fun i ↦ Binary.cubicDegree (l i)))
    (h : ∀ i, n i*r i + n i*r i = 6400*l i)
    (ha : ReadVec x (fun i ↦ (w i).1)) (hb : ReadVec x (fun i ↦ (w i).2))
    (hz : PF x z) (hu : PF x u) :
    PB x (fun i ↦ Binary.modulationBit (h i) (w i) (z i) (u i) = true) := by
  have hp := parityVal hn hr hl hc h (w := w) ha hb hu
  refine (hp.eq (pairingVal hl hz hu)).congr ?_
  intro i
  rw [Binary.modulationBit, decide_eq_true_eq]
  exact (ZMod.val_injective 2).eq_iff

end ExplicitRIP.Bounded.AtomWord

#print axioms ExplicitRIP.Bounded.AtomWord.pairingVal
#print axioms ExplicitRIP.Bounded.AtomWord.readBlock
#print axioms ExplicitRIP.Bounded.AtomWord.poly
#print axioms ExplicitRIP.Bounded.AtomWord.parityVal
#print axioms ExplicitRIP.Bounded.AtomWord.modulation
