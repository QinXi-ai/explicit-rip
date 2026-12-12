import MinskyFinite
import MinskyMachine

/-!
# Explicitly bounded register numbers and instruction addresses

Both the bank width and the control labels depend only on the fixed
source machine. In particular the width is independent of input values.
-/

namespace ExplicitRIP.Bounded

namespace Instruction

def register : Instruction → ℕ
  | .inc r _ | .dec r _ _ => r
  | .halt => 0

def pack {R L : ℕ} (o : Instruction) (hr : o.register < R)
    (hv : o.Valid L) : FiniteInstruction R L :=
  match o with
  | .inc r a => .inc ⟨r,hr⟩ ⟨a,hv⟩
  | .dec r z a => .dec ⟨r,hr⟩ ⟨z,hv.1⟩ ⟨a,hv.2⟩
  | .halt => .halt

end Instruction

def FiniteInstruction.raw {R L : ℕ} : FiniteInstruction R L → Instruction
  | .inc r a => .inc r.val a.val
  | .dec r z a => .dec r.val z.val a.val
  | .halt => .halt

theorem Instruction.pack_raw {R L : ℕ} (o : Instruction) (hr : o.register < R)
    (hv : o.Valid L) : (o.pack hr hv).raw = o := by
  cases o <;> rfl

theorem FiniteInstruction.raw_halt {R L : ℕ} (o : FiniteInstruction R L) :
    o.raw = .halt ↔ o = .halt := by cases o <;> simp [raw]

def FiniteMachine.load (F : FiniteMachine) (s : Registers) : F.Bank := fun r ↦ s r.val

namespace Machine

def slotsFor : List Instruction → ℕ
  | [] => 3
  | o :: ops => max (o.register+1) (slotsFor ops)

theorem slotsFor_min (ops : List Instruction) : 3 ≤ slotsFor ops := by
  induction ops with
  | nil => exact le_rfl
  | cons o ops ih =>
    rw [slotsFor]
    omega

theorem slotsFor_bound {ops : List Instruction} {o : Instruction} (h : o ∈ ops) :
    o.register < slotsFor ops := by
  induction ops with
  | nil => simp at h
  | cons w ops ih =>
    rcases List.mem_cons.mp h with rfl|h
    · rw [slotsFor]
      omega
    · have := ih h
      rw [slotsFor]
      omega

def finite (M : Machine) : FiniteMachine where
  slots := slotsFor M.code
  labels := M.code.length
  inputs := slotsFor_min _
  nonempty := List.length_pos_iff.mpr M.nonempty
  code a := (M.code.get a).pack (slotsFor_bound (List.get_mem _ _))
    (M.valid _ (List.get_mem _ _))

theorem raw_code (M : Machine) (a : Fin M.code.length) :
    M.code[a.val]? = some (M.finite.code a).raw := by
  rw [List.getElem?_eq_getElem a.isLt]
  exact congrArg some (Instruction.pack_raw _ _ _).symm

end Machine
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Machine.slotsFor_bound
#print axioms ExplicitRIP.Bounded.Machine.raw_code
