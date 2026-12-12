import WordFamily
import WordFrameBit
import WordAtom
import WordColor

/-! # Unpacking the actual mixed-radix indices -/

open ExplicitRIP.Geometry ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.FrameSearch

namespace ExplicitRIP.Bounded

variable {I : Type} {x j E : I → ℕ}

theorem PT.unpack {u v : I → ℕ} {A B : I → Type}
    (a : ∀ i, A i ≃ Fin (u i)) (b : ∀ i, B i ≃ Fin (v i))
    (p : ∀ i, A i × B i) (hv : PT x v)
    (hp : PT x (fun i ↦ (pairIndex (a i) (b i) (p i)).val)) :
    PT x (fun i ↦ (a i (p i).1).val) ∧ PT x (fun i ↦ (b i (p i).2).val) := by
  let z := fun i ↦ (a i (p i).1, b i (p i).2)
  constructor
  · refine (hp.div hv).congr fun i ↦ ?_
    change (finProdFinEquiv.symm (finProdFinEquiv (z i))).1.val = _
    rw [Equiv.symm_apply_apply]
  · refine (hp.mod hv).congr fun i ↦ ?_
    change (finProdFinEquiv.symm (finProdFinEquiv (z i))).2.val = _
    rw [Equiv.symm_apply_apply]

theorem PT.atom (a : ∀ i, Admissible (j i) (E i))
    (p : ∀ i, Atom (Scalar (j i)) (m (j i) (E i)) (ModLabel (E i)))
    (hq : PT x (fun i ↦ q (E i))) (ht : PT x (fun i ↦ T (E i)))
    (hp : PT x (fun i ↦ (atomIndex (a i) (p i)).val)) :
    PT x (fun i ↦ (vectorIndex _ _ (p i).1.1).val) ∧
    PT x (fun i ↦ (vectorIndex _ _ (p i).1.2.1).val) ∧
    PT x (fun i ↦ (vectorIndex _ _ (p i).1.2.2).val) ∧ PF x (fun i ↦ (p i).2) := by
  let e := fun i ↦ tupleIndex (a i)
  let f := fun i ↦ pairIndex (e i) (e i)
  obtain ⟨hu,hv⟩ := unpack (fun i ↦ pairIndex (e i) (f i))
    (fun i ↦ Binary.code (100*E i)) p ht hp
  obtain ⟨hs,hr⟩ := unpack e f (fun i ↦ (p i).1) (hq.mul hq) hu
  obtain ⟨hl,hm⟩ := unpack e e (fun i ↦ (p i).1.2) hq hr
  exact ⟨hs,hl,hm,hv⟩

theorem PT.unpackRow (a : ∀ i, Admissible (j i) (E i)) (p : ∀ i, BaseRow (j i) (E i))
    (H : Ready x j) (hq : PT x (fun i ↦ q (E i))) (ht : PT x (fun i ↦ T (E i)))
    (hp : PT x (fun i ↦ (rowIndex (a i) (p i)).val)) :
    PT x (fun i ↦ (p i).1.1.val) ∧
    PT x (fun i ↦ (finFunctionFinEquiv (p i).1.2.1).val) ∧
    PT x (fun i ↦ (p i).1.2.2.val) ∧
    PT x (fun i ↦ (atomIndex (a i) (p i).2).val) := by
  obtain ⟨hf,ha⟩ := unpack (fun i ↦ frameRowIndex (j i)) (fun i ↦ atomIndex (a i))
    p ((hq.pow_const 3).mul ht) hp
  obtain ⟨hu,hv⟩ := unpack (fun i ↦ Equiv.refl (ScalarRow (j i)))
    (fun i ↦ pairIndex (finFunctionFinEquiv (n:=batch (j i)) (m:=K (j i)))
      (Equiv.refl (MaskRow (j i)))) (fun i ↦ (p i).1) (H.seedRows.mul H.rowsS.run) hf
  obtain ⟨hr,hs⟩ := unpack (fun i ↦ finFunctionFinEquiv (n:=batch (j i)) (m:=K (j i)))
    (fun i ↦ Equiv.refl (MaskRow (j i))) (fun i ↦ (p i).1.2) H.rowsS.run hv
  exact ⟨hu,hr,hs,ha⟩

theorem PT.unpackCol (a : ∀ i, Admissible (j i) (E i)) (p : ∀ i, BaseCol (j i) (E i))
    (H : Ready x j) (hq : PT x (fun i ↦ q (E i))) (ht : PT x (fun i ↦ T (E i)))
    (hp : PT x (fun i ↦ (colIndex (a i) (p i)).val)) :
    PF x (fun i ↦ (p i).1) ∧
    PT x (fun i ↦ (p i).2.1.val) ∧
    PT x (fun i ↦ (p i).2.2.1.val) ∧
    PT x (fun i ↦ (atomIndex (a i) (p i).2.2.2.1).val) ∧
    PT x (fun i ↦ (p i).2.2.2.2.1.val) ∧
    PT x (fun i ↦ (p i).2.2.2.2.2.val) := by
  let e := fun i ↦ (Binary.code _).trans (finCongr (Q_bits (j i)).symm)
  let s := fun i ↦ Equiv.refl (FirstSeed (j i))
  let t := fun i ↦ Equiv.refl (SecondSeed (j i))
  let g := fun i ↦ pairIndex (atomIndex (a i)) (frameColIndex (j i))
  let z := fun i ↦ pairIndex (t i) (g i)
  have hR := H.inputSize.mul H.r
  have hA := ((hq.pow_const 3).mul ht).mul hR
  obtain ⟨he,h₁⟩ := unpack e (fun i ↦ pairIndex (s i) (z i)) p (H.k.mul (H.l.mul hA)) hp
  obtain ⟨hs,h₂⟩ := unpack s z (fun i ↦ (p i).2) (H.l.mul hA) h₁
  obtain ⟨hτ,h₃⟩ := unpack t g (fun i ↦ (p i).2.2) hA h₂
  obtain ⟨ha,h₄⟩ := unpack (fun i ↦ atomIndex (a i)) (fun i ↦ frameColIndex (j i))
    (fun i ↦ (p i).2.2.2) hR h₃
  obtain ⟨hu,hv⟩ := unpack (fun i ↦ Equiv.refl (InputIndex (j i)))
    (fun i ↦ Equiv.refl (BlockIndex (j i))) (fun i ↦ (p i).2.2.2.2) H.r h₄
  exact ⟨he,hs,hτ,ha,hu,hv⟩

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PT.unpackRow
#print axioms ExplicitRIP.Bounded.PT.unpackCol
