import BitProgram

/-! # Execute the TM2 simulator on binary inputs

Run the actual TM2 transitions with a finite fuel supply. Only a halted
configuration returns a word. In particular, the empty word for zero is
distinct from failure to halt. Expected values use ordinary arithmetic.
-/

open ExplicitRIP.Bounded ExplicitRIP.Tape
namespace ExplicitRIP.Examples.BitSmoke

def run (F : FiniteMachine) (n i j fuel : ℕ) : Option (List Symbol) :=
  let P := binary F
  let rec go (s : P.State) : ℕ → Option (List Symbol)
    | 0 => if s.l.isNone then some (s.stk P.io) else none
    | t+1 =>
      if s.l.isNone then some (s.stk P.io)
      else (P.tick (some s)).bind fun u ↦ go u t
  go (P.beginAt n i j) fuel

def echo : FiniteMachine := ⟨3, 1, by decide, by decide, fun _ ↦ .halt⟩

def increment : FiniteMachine where
  slots := 3
  labels := 2
  inputs := by decide
  nonempty := by decide
  code pc := match pc.val with
    | 0 => .inc 0 1
    | _ => .halt

/-- Taking the zero branch increments the result, making the branch observable. -/
def decrementOrOne : FiniteMachine where
  slots := 3
  labels := 3
  inputs := by decide
  nonempty := by decide
  code pc := match pc.val with
    | 0 => .dec 0 1 2
    | 1 => .inc 0 2
    | _ => .halt

/-- Accumulate twice the second input and once the third to detect a swap. -/
def weighted : FiniteMachine where
  slots := 3
  labels := 6
  inputs := by decide
  nonempty := by decide
  code pc := match pc.val with
    | 0 => .dec 1 3 1
    | 1 => .inc 0 2
    | 2 => .inc 0 0
    | 3 => .dec 2 5 4
    | 4 => .inc 0 3
    | _ => .halt

-- Fix the input convention independently of the executable decoder.
#guard packet 0 6 2 == [none, some true, some true, some false, none, some true, some false, none]
#guard run echo 0 0 0 4 == none
#guard run echo 0 0 0 5 == some []

-- Include long carries and borrows, both within a word and across its boundary.
def inputs : List ℕ := [0,1,2,3,7,8,11,12,13,15,16,127,128,255,256]
#guard inputs.all fun n ↦ run echo n 6 2 64 == some (word n)
#guard inputs.all fun n ↦ run increment n 0 0 64 == some (word (n+1))
#guard inputs.all fun n ↦ run decrementOrOne n 0 0 64 == some (word (if n = 0 then 1 else n-1))
#guard (List.range 4).all fun n ↦ (List.range 4).all fun i ↦ (List.range 4).all fun j ↦
  run weighted n i j 256 == some (word (n+2*i+j))
#guard run weighted 7 8 4 512 == some (word 27)

end ExplicitRIP.Examples.BitSmoke
