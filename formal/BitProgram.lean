import BitStatement
import MinskyFinite
import Mathlib.Tactic.DeriveFintype

/-! # A finite-control binary simulator in Mathlib's TM2 model

The I/O stack is the only scratch stack. At an instruction boundary
the other stacks store the counters, with the low bit on top. A carry
or borrow moves a run of equal digits to the scratch stack. Unwinding
restores one flipped digit per transition.
-/

open Turing Function ExplicitRIP.Bounded
namespace ExplicitRIP.Tape

inductive Label (F : FiniteMachine)
  | loadX | loadR | loadC | send
  | run (a : Fin F.labels)
  | carry (r : Fin F.slots) (a : Fin F.labels)
  | borrow (r : Fin F.slots) (a : Fin F.labels)
  | restore (r : Fin F.slots) (a : Fin F.labels) (b : Bool)
  deriving Fintype

instance {F : FiniteMachine} : Inhabited (Label F) := ⟨.loadX⟩

abbrev Key (F : FiniteMachine) := Option (Fin F.slots)
abbrev Stacks (F : FiniteMachine) := Key F → List Symbol
abbrev Instr (F : FiniteMachine) := TM2.Stmt (fun _ : Key F ↦ Symbol) (Label F) Symbol
abbrev Config (F : FiniteMachine) := TM2.Cfg (fun _ : Key F ↦ Symbol) (Label F) Symbol

def r1 (F : FiniteMachine) : Fin F.slots := ⟨1, by have := F.inputs; omega⟩
def r2 (F : FiniteMachine) : Fin F.slots := ⟨2, F.inputs⟩

variable {F : FiniteMachine}

def jump (q : Label F) : Instr F := .load (fun _ ↦ none) (.goto (fun _ ↦ q))

def readTop (_ : Symbol) (b : Option Symbol) : Symbol := b.join

def receive (r : Fin F.slots) (q a : Label F) : Instr F :=
  .pop none readTop (.branch Option.isSome (.push (some r) id (jump q)) (jump a))

def program (F : FiniteMachine) : Label F → Instr F
  | .loadX => receive F.output .loadX .loadR
  | .loadR => receive (r1 F) .loadR .loadC
  | .loadC => receive (r2 F) .loadC (.run F.start)
  | .send => .pop (some F.output) readTop
      (.branch Option.isSome (.push none id (jump .send)) .halt)
  | .run pc =>
    match F.code pc with
    | .inc r a => jump (.carry r a)
    | .dec r z a => .peek (some r) readTop
        (.branch Option.isSome (jump (.borrow r a)) (jump (.run z)))
    | .halt => jump .send
  | .carry r a => .pop (some r) readTop
      (.branch (fun b ↦ b.getD false)
        (.push none (fun _ ↦ some false) (jump (.carry r a)))
        (.push (some r) (fun _ ↦ some true) (jump (.restore r a false))))
  | .borrow r a => .pop (some r) readTop
      (.branch (fun b ↦ b.getD false)
        (.peek (some r) readTop
          (.branch Option.isSome
            (.push (some r) (fun _ ↦ some false) (jump (.restore r a true)))
            (jump (.restore r a true))))
        (.push none (fun _ ↦ some false) (jump (.borrow r a))))
  | .restore r a b => .pop none readTop
      (.branch Option.isSome
        (.push (some r) (fun _ ↦ some b) (jump (.restore r a b)))
        (jump (.run a)))

abbrev binary (F : FiniteMachine) : Machine where
  K := Key F
  Λ := Label F
  σ := Symbol
  finiteK := inferInstance
  finiteΛ := inferInstance
  finiteσ := inferInstance
  eqK := inferInstance
  start := inferInstance
  initial := ⟨none⟩
  io := none
  code := program F

def cfg (q : Label F) (s : Stacks F) : Config F := ⟨some q,none,s⟩

def bank (F : FiniteMachine) (s : F.Bank) : Stacks F
  | none => []
  | some r => digits (s r)

def Steps (F : FiniteMachine) (cost : ℕ) (s u : Config F) : Prop :=
  ∃ t ≤ cost, (binary F).tick^[t] (some s) = some u

namespace Steps

variable {s u v : Config F} {m n : ℕ}

theorem refl (s : Config F) : Steps F 0 s s := ⟨0, le_rfl,rfl⟩

theorem one (h : TM2.step (program F) s = some u) : Steps F 1 s u :=
  ⟨1,le_rfl,h⟩

theorem trans (h : Steps F m s u) (k : Steps F n u v) : Steps F (m+n) s v := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := k
  refine ⟨a+b,Nat.add_le_add ha hb,?_⟩
  rw [Nat.add_comm,Function.iterate_add_apply,he]
  exact hf

theorem mono (h : Steps F m s u) (k : m ≤ n) : Steps F n s u := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha.trans k,he⟩

end Steps
end ExplicitRIP.Tape

#print axioms ExplicitRIP.Tape.binary
#print axioms ExplicitRIP.Tape.Steps.trans
