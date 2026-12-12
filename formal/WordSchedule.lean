import WordBounds
import BoundedPick

/-! # The schedule, its range tests, and all powers needed for indexing -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.Schedule

variable {I : Type} {x n : I → ℕ}

section
variable (hn : PT x n)
include hn

theorem level : PT x (fun i ↦ J (n i)) :=
  (hn.log.log.log.sub (PT.const x 21)).div (PT.const x 448)

theorem envelope : PT x (fun i ↦ 4*(n i+1)) := (PT.const x 4).mul (hn.add (PT.const x 1))

theorem batches : PT x (fun i ↦ batch (J (n i))) := by
  refine (PT.const x 2).pow ((PT.const x 40).mul (level hn)) (envelope hn) ?_
  intro i
  apply size_le
  have hw := width_le (n i)
  have h : 40*J (n i) < batch (J (n i)) := Nat.lt_two_pow_self
  have hl := Nat.le_self_pow (by decide : 100 ≠ (0:ℕ)) (batch (J (n i)))
  omega

theorem incrementValue : PT x (fun i ↦ increment multiplier (J (n i))) :=
  ((PT.const x (800*multiplier)).mul (level hn)).mul (batches hn)

theorem exponent : PT x (fun i ↦ F (n i)) := by
  have hs := incrementValue hn
  have hj := level hn
  have hz := (((PT.const x 80).mul hj).mul (batches hn)).add ((PT.const x 520).mul hj)
  exact ((hn.log.sub hz).div ((PT.const x 960100).mul hs)).mul hs

theorem frameSpace : PT x (fun i ↦ 2^(batch (J (n i))^100)) :=
  (PT.const x 2).pow ((batches hn).pow_const 100) (envelope hn)
    (fun i ↦ size_le ((width_le (n i)).trans (Nat.le_succ _)))

theorem admissible : PB x (fun i ↦ Admissible (J (n i)) (F (n i))) := by
  have hj := level hn
  have hm : PT x (fun i ↦ minimum (J (n i))) := by
    refine (PT.const x 2).pow ((PT.const x 448).mul hj) (envelope hn) ?_
    intro i
    have hw := width_le (n i)
    rw [batch,← pow_mul] at hw
    have hl := Nat.lt_two_pow_self (n := 40*J (n i)*100)
    exact size_le (by omega)
  have hs := (PT.const x multiplier).le (batches hn)
  refine (((PT.const x 4).le hj).and ((hm.le (exponent hn)).and hs)).congr fun i ↦ ?_
  have hd : increment multiplier (J (n i)) ∣ F (n i) := dvd_mul_left _ _
  exact ⟨fun h ↦ ⟨h.1,h.2.1,hd,h.2.2⟩,fun h ↦ ⟨h.level,h.size,h.sampler⟩⟩

theorem fieldSize : PT x (fun i ↦ q (F (n i))) := by
  refine (PT.const x 2).pow ((PT.const x 320000).mul (exponent hn)) (envelope hn) ?_
  intro i
  have h := fits (n i)
  unfold colBits rowBits at h
  exact size_le (by unfold d; omega)

theorem rowsBits : PT x (fun i ↦ rowBits (J (n i)) (F (n i))) :=
  (((PT.const x 960100).mul (exponent hn)).add (((PT.const x 80).mul (level hn)).mul
    (batches hn))).add ((PT.const x 490).mul (level hn))

theorem colsBits : PT x (fun i ↦ colBits (J (n i)) (F (n i))) :=
  (rowsBits hn).add ((PT.const x 30).mul (level hn))

theorem tensorBits : PT x (fun i ↦ U (n i)) :=
  (PT.const x 2).mul (((hn.clog.sub (colsBits hn)).add (PT.const x 1)).div (PT.const x 2))

theorem countRows : PT x (fun i ↦ M (n i)) :=
  (PT.const x 2).pow (((rowsBits hn).add (tensorBits hn)).add ((PT.const x 2).mul (level hn)))
    (envelope hn) (fun i ↦ rows_le (n i))

theorem order : PT x (fun i ↦ Slow.order (n i)) :=
  (PT.const x 2).pow ((PT.const x 640077).mul (exponent hn))
    (envelope hn) (fun i ↦ order_le (n i))

theorem baseRows : PT x (fun i ↦ 2^rowBits (J (n i)) (F (n i))) :=
  (PT.const x 2).pow (rowsBits hn) (envelope hn) fun i ↦ by
    have h := fits (n i)
    unfold colBits at h
    exact size_le (by omega)

theorem baseCols : PT x (fun i ↦ 2^colBits (J (n i)) (F (n i))) :=
  (PT.const x 2).pow (colsBits hn) (envelope hn) fun i ↦
    size_le ((fits (n i)).trans (Nat.le_add_right _ 2))

theorem walshOrder : PT x (fun i ↦ 2^U (n i)) :=
  (PT.const x 2).pow (tensorBits hn) (envelope hn) fun i ↦
    size_le ((Nat.le_add_left _ _).trans (finalBits (n i)))

end
end ExplicitRIP.Bounded.Schedule

#print axioms ExplicitRIP.Bounded.Schedule.admissible
#print axioms ExplicitRIP.Bounded.Schedule.frameSpace
#print axioms ExplicitRIP.Bounded.Schedule.countRows
#print axioms ExplicitRIP.Bounded.Schedule.order
