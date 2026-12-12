import WordResize

/-! # A bounded program when the requested dimension is the row count

The base schedule is unchanged. The Walsh tensor length now uses the
row budget. Every column of the tensor is used, and only the enlarged
row index wraps around. All size estimates hold also for zero rows.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

variable {I : Type} {x m : I → ℕ}

namespace Schedule

abbrev rowU (m : ℕ) := rowTensor (J m) (F m) m
abbrev N (m : ℕ) := Slow.columns multiplier m

theorem rowBits_total (m : ℕ) :
    rowBits (J m) (F m) + rowU m + 2 * J m = Nat.log 2 m := by
  have h := fits m
  unfold colBits at h
  unfold rowU rowTensor
  omega

theorem columns_eq (m : ℕ) : N m = 2 ^ (Nat.log 2 m + 28 * J m) := by
  change 2 ^ (colBits (J m) (F m) + rowU m) = _
  unfold colBits
  congr 1
  have := rowBits_total m
  omega

theorem columns_le (m : ℕ) : N m ≤ (m + 1)^2 := by
  have h := fits m
  unfold colBits at h
  have hp := Nat.pow_log_le_add_one 2 m
  rw [columns_eq, pow_add, sq]
  exact Nat.mul_le_mul hp ((Nat.pow_le_pow_right (by decide) (by omega)).trans hp)

theorem rowTensorBits (hm : PT x m) : PT x (fun i ↦ rowU (m i)) :=
  hm.log.sub ((rowsBits hm).add ((PT.const x 2).mul (level hm)))

theorem rowWalshOrder (hm : PT x m) : PT x (fun i ↦ 2 ^ rowU (m i)) := by
  refine (PT.const x 2).pow (rowTensorBits hm) (hm.add (PT.const x 1)) ?_
  intro i
  have := rowBits_total (m i)
  exact (Nat.pow_le_pow_right (by decide) (show rowU (m i) ≤ Nat.log 2 (m i) by omega)).trans
    (Nat.pow_log_le_add_one 2 _)

theorem countColumns (hm : PT x m) : PT x (fun i ↦ N (m i)) :=
  (PT.const x 2).pow ((colsBits hm).add (rowTensorBits hm))
    ((hm.add (PT.const x 1)).pow_const 2) (fun i ↦ columns_le (m i))

end Schedule

open Schedule

noncomputable def Construction.rowTable (m : ℕ) : Signs m (N m) :=
  Slow.byRows multiplier m (Construction.signs (J m) (F m))

theorem PB.rowTable (hm : PT x m) {p : ∀ i, Fin (m i)} {w : ∀ i, Fin (N (m i))}
    (hp : PT x (fun i ↦ (p i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PB x (fun i ↦ Construction.rowTable (m i) (p i) (w i) = true) := by
  let a := fun i ↦ rowBits (J (m i)) (F (m i))
  let b := fun i ↦ colBits (J (m i)) (F (m i))
  let u := fun i ↦ rowU (m i)
  let r := fun i ↦ splitIndex (u i) (a i) (modulo (p i).val)
  let s := fun i ↦ splitIndex (u i) (b i) (w i)
  have hu := rowWalshOrder hm
  have ha := baseRows hm
  have hb := baseCols hm
  have hr : PT x (fun i ↦ (p i).val % 2 ^ (a i + u i)) :=
    hp.mod ((ha.mul hu).congr fun _ ↦ (pow_add _ _ _).symm)
  have h₁ := PB.walshBit (v := fun i ↦ (s i).1) (w := fun i ↦ (r i).1)
    (rowTensorBits hm) hu (hw.div hb) (hr.div ha)
  have h₂ := PB.selected hm (p := fun i ↦ (r i).2) (w := fun i ↦ (s i).2)
    (hr.mod ha) (hw.mod hb)
  refine (h₁.iff h₂).congr fun i ↦ ?_
  change (_ ↔ _) ↔ (Algorithm.walshBit (s i).1 (r i).1 ==
    Construction.signs (J (m i)) (F (m i)) (r i).2 (s i).2) = true
  simp

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Schedule.columns_eq
#print axioms ExplicitRIP.Bounded.Schedule.columns_le
#print axioms ExplicitRIP.Bounded.Schedule.countColumns
#print axioms ExplicitRIP.Bounded.PB.rowTable
