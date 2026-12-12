import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate

/-! # A finite deterministic register machine

All register numbers and jump destinations are literals of the finite
instruction table. A positive decrement consumes one unit. A zero branch
leaves all registers unchanged. Execution begins at address zero and reaches
an explicit halt instruction after exactly the indicated number of steps.
-/

namespace ExplicitRIP.Bounded

abbrev Registers := ℕ → ℕ

def input (n i j : ℕ) : Registers
  | 0 => n
  | 1 => i
  | 2 => j
  | _ + 3 => 0

def put (s : Registers) (r a : ℕ) : Registers := fun k ↦ if k = r then a else s k

def incAt (s : Registers) (r : ℕ) := put s r (s r + 1)
def decAt (s : Registers) (r : ℕ) := put s r (s r - 1)

@[simp] theorem put_same (s : Registers) (r a : ℕ) : put s r a r = a := by simp [put]

theorem put_other {k r : ℕ} (s : Registers) (a : ℕ) (h : k ≠ r) : put s r a k = s k :=
  ite_eq_right h

@[simp] theorem put_self (s : Registers) (r : ℕ) : put s r (s r) = s := by
  funext k
  by_cases h : k = r <;> simp [put,h]

@[simp] theorem put_put (s : Registers) (r a b : ℕ) : put (put s r a) r b = put s r b := by
  funext k
  by_cases h : k = r <;> simp [put,h]

theorem decAt_zero {s : Registers} {r : ℕ} (h : s r = 0) : decAt s r = s := by
  rw [decAt, show s r - 1 = s r by omega, put_self]

inductive Instruction
  | inc (r next : ℕ)
  | dec (r z pos : ℕ)
  | halt

def Instruction.Valid (N : ℕ) : Instruction → Prop
  | .inc _ next => next < N
  | .dec _ z pos => z < N ∧ pos < N
  | .halt => True

structure Machine where
  code : List Instruction
  nonempty : code ≠ []
  valid : ∀ op ∈ code, Instruction.Valid code.length op

namespace Machine

def step (M : Machine) : Option (ℕ × Registers) → Option (ℕ × Registers)
  | none => none
  | some (a,s) =>
    match M.code[a]? with
    | some (.inc r next) => some (next,incAt s r)
    | some (.dec r z pos) =>
      if s r = 0 then some (z,s) else some (pos,decAt s r)
    | some .halt | none => none

def Steps (M : Machine) (a : ℕ) (s : Registers) (t b : ℕ) (u : Registers) : Prop :=
  M.step^[t] (some (a,s)) = some (b,u)

namespace Steps

variable {M : Machine} {a b c t v r next z pos : ℕ} {s u w : Registers}

theorem refl (M : Machine) (a : ℕ) (s : Registers) : M.Steps a s 0 a s := rfl

theorem trans (h : M.Steps a s t b u) (h' : M.Steps b u v c w) :
    M.Steps a s (t+v) c w := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h, h']

theorem inc (s : Registers) (h : M.code[a]? = some (.inc r next)) :
    M.Steps a s 1 next (incAt s r) := by
  change M.step (some (a,s)) = _
  rw [step,h]

theorem decZero (h : M.code[a]? = some (.dec r z pos)) (hs : s r = 0) :
    M.Steps a s 1 z s := by
  change M.step (some (a,s)) = _
  simp only [step,h,ite_eq_left hs]

theorem decPos (h : M.code[a]? = some (.dec r z pos)) (hs : 0 < s r) :
    M.Steps a s 1 pos (decAt s r) := by
  change M.step (some (a,s)) = _
  simp only [step,h,ite_eq_right (Nat.ne_of_gt hs)]

theorem deterministic (h : M.Steps a s t b u) (h' : M.Steps a s t c w) :
    b = c ∧ u = w :=
  Prod.mk.inj (Option.some.inj (h.symm.trans h'))

end Steps
end Machine

def outputs (M : Machine) (n i j t out : ℕ) : Prop :=
  ∃ b u, M.Steps 0 (input n i j) t b u ∧ M.code[b]? = some .halt ∧ u 0 = out

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Machine.Steps.trans
#print axioms ExplicitRIP.Bounded.Machine.Steps.deterministic
#print axioms ExplicitRIP.Bounded.outputs
