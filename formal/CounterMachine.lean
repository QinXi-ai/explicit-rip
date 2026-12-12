import Mathlib.Data.Nat.Basic

/-! # Fixed counter expressions with an explicit work measure

Slot numbers are literals in the program. An iteration exposes a pair
of new slots, the current index and accumulator. The upper bound is
evaluated just once. No instruction consults a table, calls a function
on natural numbers, or performs arithmetic other than a unit change.
The second output component is a cost annotation, never an input.
-/

namespace ExplicitRIP.Bounded

abbrev Store := ℕ → ℕ

def push (x : Store) (t a : ℕ) : Store
  | 0 => t
  | 1 => a
  | k + 2 => x k

inductive Counter
  | zero
  | read (slot : ℕ)
  | inc (p : Counter)
  | dec (p : Counter)
  | up (p : Counter)
  | ifZero (t p q : Counter)
  | loop (n z step : Counter)

namespace Counter

def steps (body : Store → ℕ × ℕ) (x : Store) (z : ℕ) : ℕ → ℕ × ℕ
  | 0 => (z, 0)
  | t+1 =>
    let prev := steps body x z t
    let next := body (push x t prev.1)
    (next.1, prev.2 + next.2 + 1)

/-- Reading a counter of value v charges v+1 for a copy, up to the
constant cost of transferring one unit. Branches evaluate one arm. -/
def run : Counter → Store → ℕ × ℕ
  | .zero, _ => (0, 1)
  | .read k, x => (x k, x k + 1)
  | .inc p, x =>
    let a := run p x
    (a.1 + 1, a.2 + 1)
  | .dec p, x =>
    let a := run p x
    (a.1 - 1, a.2 + 1)
  | .up p, x =>
    let a := run p (fun i ↦ x (i+2))
    (a.1, a.2 + 1)
  | .ifZero t p q, x =>
    let a := run t x
    let b := if a.1 = 0 then run p x else run q x
    (b.1, a.2 + b.2 + 1)
  | .loop n z step, x =>
    let count := run n x
    let init := run z x
    let result := steps (run step) x init.1 count.1
    (result.1, count.2 + init.2 + result.2 + 1)

theorem up_push (p : Counter) (x : Store) (t a : ℕ) :
    (up p).run (push x t a) = ((p.run x).1, (p.run x).2 + 1) := rfl

theorem steps_le {body : Store → ℕ × ℕ} (h : ∀ x, (body x).1 ≤ (body x).2)
    (x : Store) (z t : ℕ) :
    (steps body x z t).1 ≤ z + (steps body x z t).2 := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t =>
    let prev := steps body x z t
    have hh := h (push x t prev.1)
    change (body (push x t prev.1)).1 ≤ z + (prev.2 + (body (push x t prev.1)).2 + 1)
    omega

theorem output_le (p : Counter) (x : Store) : (p.run x).1 ≤ (p.run x).2 := by
  induction p generalizing x with
  | zero => exact Nat.zero_le _
  | read k => exact Nat.le_succ _
  | inc p hp => exact Nat.succ_le_succ (hp x)
  | dec p hp => exact Nat.le_trans (Nat.sub_le _ 1) (Nat.le_trans (hp x) (Nat.le_succ _))
  | up p hp => exact Nat.le_trans (hp (fun i ↦ x (i+2))) (Nat.le_succ _)
  | ifZero t p q _ hp hq =>
    simp only [run]
    split
    · have := hp x
      omega
    · have := hq x
      omega
  | loop n z step _ hz hs =>
    have h := steps_le hs x (z.run x).1 (n.run x).1
    have := hz x
    simp only [run]
    omega

end Counter
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Counter.output_le
