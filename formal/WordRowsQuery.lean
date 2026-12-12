import WordRowsSchedule
import CounterSimulation
import MinskyMachine

/-! # One three-input program for the prescribed-row family

The inputs are the row count, a row selector, and a zero-based column.
Selector zero requests the column count or sparsity order. All valid
requests fit one polynomial envelope, including the two headers at m = 0.
-/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.Bounded.Schedule

namespace ExplicitRIP.Bounded.Construction

noncomputable def rowReply (m r c : ℕ) : ℕ :=
  if h : 0 < r ∧ r ≤ m ∧ c < N m then
    if rowTable m ⟨r-1, by omega⟩ ⟨c, h.2.2⟩ then 1 else 0
  else if r = 0 then
    if c = 0 then N m else if c = 1 then Slow.order m else 0
  else 0

theorem rowReply_columns (m : ℕ) : rowReply m 0 0 = N m := by simp [rowReply]
theorem rowReply_order (m : ℕ) : rowReply m 0 1 = Slow.order m := by simp [rowReply]

theorem rowReply_entry (m : ℕ) (i : Fin m) (j : Fin (N m)) :
    rowReply m (i.val + 1) j.val = if rowTable m i j then 1 else 0 := by
  simp [rowReply, show i.val + 1 ≤ m from i.isLt, j.isLt]

theorem rowQuery {I : Type} {x m r c : I → ℕ} (hm : PT x m) (hr : PT x r) (hc : PT x c) :
    PT x (fun i ↦ rowReply (m i) (r i) (c i)) := by
  let valid := fun i ↦ 0 < r i ∧ r i ≤ m i ∧ c i < N (m i)
  have hn := countColumns hm
  have hg : PB x valid := ((PT.const x 0).lt hr).and ((hr.le hm).and (hc.lt hn))
  refine PT.byTest hg ?_ ?_
  · let B := {i // valid i}
    let e : B → I := Subtype.val
    have hvalid (i : B) : 0 < r (e i) ∧ r (e i) ≤ m (e i) ∧ c (e i) < N (m (e i)) :=
      i.property
    let v : ∀ i : B, Fin (m (e i)) := fun i ↦ ⟨r (e i) - 1, by have := hvalid i; omega⟩
    let w : ∀ i : B, Fin (N (m (e i))) := fun i ↦ ⟨c (e i), (hvalid i).2.2⟩
    have he := PT.input (x ∘ e)
    have h := PB.rowTable (hm.pull e he) (p := v) (w := w)
      ((hr.pull e he).sub (PT.const _ 1)) (hc.pull e he)
    exact h.test.congr fun i ↦ by rw [rowReply, dite_eq_left (hvalid i)]
  · have hk := (hc.eq (PT.const x 1)).ite (Schedule.order hm) (PT.const x 0)
    have hh := (hc.eq (PT.const x 0)).ite hn hk
    have hz := (hr.eq (PT.const x 0)).ite hh (PT.const x 0)
    exact (hz.pull Subtype.val (PT.input _)).congr fun i ↦ by
      rw [rowReply, dite_eq_right i.property]

structure RowRequest where
  m : ℕ
  r : ℕ
  c : ℕ
  hr : r ≤ m
  hc : c ≤ (m + 1)^2

namespace RowRequest

def tape (u : RowRequest) := input u.m u.r u.c

theorem first : Within m r := (Within.val m).mono hr

theorem second : Within m c := ((Within.val m).add (Within.const m 1) |>.pow 2).mono hc

theorem counter : PC tape m (fun u ↦ rowReply u.m u.r u.c) := by
  let v := fun u : RowRequest ↦ Nat.pair u.m (Nat.pair u.r u.c)
  have hx := PT.input v
  have hm : PT v m := hx.left.congr fun _ ↦ by simp [v]
  have hr : PT v r := hx.right.left.congr fun _ ↦ by simp [v]
  have hc : PT v c := hx.right.right.congr fun _ ↦ by simp [v]
  have gm : PC tape m m := PC.read tape m 0 (Within.val m)
  have gr : PC tape m r := PC.read tape m 1 first
  have gc : PC tape m c := PC.read tape m 2 second
  exact (rowQuery hm hr hc).counter (gm.pair (gr.pair gc))

end RowRequest
end ExplicitRIP.Bounded.Construction

#print axioms ExplicitRIP.Bounded.Construction.rowQuery
#print axioms ExplicitRIP.Bounded.Construction.RowRequest.counter
