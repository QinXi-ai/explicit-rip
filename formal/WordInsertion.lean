import WordField
import WordFrameWalsh
import SignAlgorithmFrame

/-! # Scalar phase and the missing coordinate in the seed tensor -/

open ExplicitRIP.SignAlgorithm ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.FrameSearch

namespace ExplicitRIP.Bounded

variable {I : Type} {x j : I → ℕ}

theorem FrameSearch.Ready.seedRows (H : Ready x j) :
    PT x (fun i ↦ K (j i) ^ batch (j i)) :=
  H.radix (H.powS 2) H.batchS (by decide)

theorem FrameSearch.Ready.inputSize (H : Ready x j) :
    PT x (fun i ↦ K (j i) ^ (batch (j i)-1)) :=
  H.k.pow (H.batchS.run.sub (PT.const x 1)) H.seedRows
    (fun _ ↦ Nat.pow_le_pow_right (Nat.pow_pos (batch_pos _)) (Nat.sub_le _ _))

theorem FrameSearch.Ready.phase (H : Ready x j) :
    Degree x (fun i ↦ 46*j i) := by
  have hu := (PT.const x 46).mul H.param
  refine ⟨hu,(PT.const x 2).pow hu H.k ?_⟩
  intro i
  rw [K_bits]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem PB.scalarBit [∀ i, NeZero (j i)] (H : Ready x j)
    {a : ∀ i, FrameGroupIndex (j i)} {z : ∀ i, ScalarRow (j i)}
    (ha : PT x (fun i ↦ (a i).1.val)) (hb : PT x (fun i ↦ (a i).2.val))
    (hz : PT x (fun i ↦ (z i).val)) :
    PB x (fun i ↦ Algorithm.scalarBit (j i) (a i) (z i) = true) := by
  have hin (v : ∀ i, BatchIndex (j i)) (hv : PT x (fun i ↦ (v i).val)) :
      PF x (fun i ↦ injectBatch (j i) (v i)) := by
    let t : ∀ i, Fin (2^(46*j i)) := fun i ↦ ⟨(v i).val,
      (v i).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩
    exact PF.decode (s := fun i ↦ 46*j i) (t := t) hv
  have hu := hin (fun i ↦ (a i).1) ha
  have ht := hin (fun i ↦ (a i).2) hb
  have hv := PF.decode (s := fun i ↦ 46*j i) (t := z) hz
  have hs := H.phase
  have he := (hu.mul (hv.pow (PT.const x 3) hs) hs).add (ht.mul hv hs) hs
  exact ((he.traceSum₂ hs).eq (PF.zero hs)).congr fun _ ↦ by
    simp only [Algorithm.scalarBit,decide_eq_true_eq]
    rfl

private theorem other_digit {n m : ℕ} (b t : Fin n) (r : Fin (m^(n-1))) (h : t ≠ b) :
    (other b r ⟨t,h⟩).val = r.val / m^(if t.val < b.val then t.val else t.val-1) % m := by
  cases n with
  | zero => exact b.elim0
  | succ n =>
    let u : Fin n := (finSuccAboveEquiv b).symm ⟨t,h⟩
    have hu : b.succAbove u = t := congrArg Subtype.val
      ((finSuccAboveEquiv b).apply_symm_apply ⟨t,h⟩)
    have he : u.val = if t.val < b.val then t.val else t.val-1 := by
      have e := congrArg Fin.val hu
      unfold Fin.succAbove at e
      split at e
      · rename_i hlt
        change u.val < b.val at hlt
        change u.val = t.val at e
        split <;> omega
      · rename_i hge
        change ¬u.val < b.val at hge
        change u.val + 1 = t.val at e
        split <;> omega
    change r.val / m^u.val % m = _
    rw [he]

theorem PT.insertAt (H : Ready x j) {a t : ∀ i, BatchIndex (j i)}
    {s : ∀ i, FirstSeed (j i)} {r : ∀ i, InputIndex (j i)}
    (ha : PT x (fun i ↦ (a i).val)) (ht : PT x (fun i ↦ (t i).val))
    (hs : PT x (fun i ↦ (s i).val)) (hr : PT x (fun i ↦ (r i).val)) :
    PT x (fun i ↦ (Algorithm.insertAt (j i) (a i) (s i) (r i) (t i)).val) := by
  have he := (ht.lt ha).ite ht (ht.sub (PT.const x 1))
  have hp := H.k.pow he H.seedRows (fun i ↦
    Nat.pow_le_pow_right (Nat.pow_pos (batch_pos _)) (by split <;> omega))
  refine ((ht.eq ha).ite hs ((hr.div hp).mod H.k)).congr ?_
  intro i
  by_cases h : t i = a i
  · simp [Algorithm.insertAt,h]
  · simp only [Algorithm.insertAt,dite_eq_right h,ite_eq_right (mt Fin.ext h)]
    exact (other_digit (a i) (t i) (r i) h).symm

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.scalarBit
#print axioms ExplicitRIP.Bounded.PT.insertAt
