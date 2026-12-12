import WordGuarantee
import CounterSimulation
import MinskyMachine

/-! # A single query program for the dimensions, precision and signs -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.Schedule

namespace ExplicitRIP.Bounded.Construction

noncomputable def reply (n r c : ℕ) : ℕ :=
  if h : 0 < r ∧ r ≤ M n ∧ c < n then
    if table n ⟨r-1,by omega⟩ ⟨c,h.2.2⟩ then 1 else 0
  else if r = 0 then
    if c = 0 then M n else if c = 1 then Slow.order n else shift n
  else 0

theorem reply_rows (n : ℕ) : reply n 0 0 = M n := by simp [reply]
theorem reply_order (n : ℕ) : reply n 0 1 = Slow.order n := by simp [reply]
theorem reply_shift (n : ℕ) : reply n 0 2 = shift n := by simp [reply]
theorem reply_entry (n : ℕ) (i : Fin (M n)) (j : Fin n) :
    reply n (i.val+1) j.val = if table n i j then 1 else 0 := by
  simp [reply,show i.val+1 ≤ M n from i.isLt,j.isLt]

theorem query {I : Type} {x n r c : I → ℕ} (hn : PT x n) (hr : PT x r) (hc : PT x c) :
    PT x (fun i ↦ reply (n i) (r i) (c i)) := by
  let good := fun i ↦ 0 < r i ∧ r i ≤ M (n i) ∧ c i < n i
  have hM := countRows hn
  have hg : PB x good := ((PT.const x 0).lt hr).and ((hr.le hM).and (hc.lt hn))
  refine PT.byTest hg ?_ ?_
  · let B := {i // good i}
    let e : B → I := Subtype.val
    have hvalid (i : B) : 0 < r (e i) ∧ r (e i) ≤ M (n (e i)) ∧ c (e i) < n (e i) :=
      i.property
    let v : ∀ i : B, Fin (M (n (e i))) := fun i ↦ ⟨r (e i) - 1, by
      have := hvalid i
      omega⟩
    let w : ∀ i : B, Fin (n (e i)) := fun i ↦ ⟨c (e i),(hvalid i).2.2⟩
    have he := PT.input (x ∘ e)
    have h := PB.table (hn.pull e he) (p := v) (w := w)
      ((hr.pull e he).sub (PT.const _ 1)) (hc.pull e he)
    exact h.test.congr fun i ↦ by rw [reply,dite_eq_left (hvalid i)]
  · have hs : PT x (fun i ↦ shift (n i)) := hM.log.div (PT.const x 2)
    have h₁ := (hc.eq (PT.const x 1)).ite (Schedule.order hn) hs
    have h₂ := (hc.eq (PT.const x 0)).ite hM h₁
    have h₃ := (hr.eq (PT.const x 0)).ite h₂ (PT.const x 0)
    exact (h₃.pull Subtype.val (PT.input _)).congr fun i ↦ by
      rw [reply,dite_eq_right i.property]

structure Request where
  n : ℕ
  r : ℕ
  c : ℕ
  hr : r ≤ 4*(n+1)
  hc : c ≤ n+2

namespace Request

def tape (u : Request) := input u.n u.r u.c

theorem first : Within n r :=
  ((Within.const n 4).mul ((Within.val n).add (Within.const n 1))).mono hr

theorem second : Within n c := ((Within.val n).add (Within.const n 2)).mono hc

theorem counter : PC tape n (fun u ↦ reply u.n u.r u.c) := by
  let v := fun u : Request ↦ Nat.pair u.n (Nat.pair u.r u.c)
  have hx := PT.input v
  have hn : PT v n := hx.left.congr fun _ ↦ by simp [v]
  have hr : PT v r := hx.right.left.congr fun _ ↦ by simp [v]
  have hc : PT v c := hx.right.right.congr fun _ ↦ by simp [v]
  have gn : PC tape n n := PC.read tape n 0 (Within.val n)
  have gr : PC tape n r := PC.read tape n 1 first
  have gc : PC tape n c := PC.read tape n 2 second
  exact (query hn hr hc).counter (gn.pair (gr.pair gc))

end Request
end ExplicitRIP.Bounded.Construction

#print axioms ExplicitRIP.Bounded.Construction.query
#print axioms ExplicitRIP.Bounded.Construction.Request.counter
