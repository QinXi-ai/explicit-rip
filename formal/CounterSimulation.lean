import BoundedProgram
import CounterArithmetic
import CounterExtras
import CounterPair

/-! # Eliminating every arithmetic instruction and accumulator clip -/

namespace ExplicitRIP.Bounded

variable {I : Type} {X : I → Store} {S f g x : I → ℕ}

theorem PC.prim (hf : PC X S f) (op : Op) : PC X S (fun i ↦ op.run (f i)) := by
  cases op with
  | left => exact hf.left
  | right => exact hf.right
  | log => exact hf.log
  | clog => exact hf.clog
  | minFac => exact hf.minFac
  | add => exact hf.left.add hf.right
  | sub => exact hf.left.sub hf.right
  | mul => exact hf.left.mul hf.right
  | div => exact hf.left.div hf.right
  | mod => exact hf.left.mod hf.right
  | xor => exact hf.left.xor hf.right
  | eq => exact (hf.left.eq hf.right).test
  | le => exact (hf.left.le hf.right).test
  | lt => exact (hf.left.lt hf.right).test

/-- Compilation is uniform in each family of valid inputs. No
quantified integer function is a primitive of the counter machine. -/
theorem PC.simulate (hf : PC X S f) (p : Program) :
    PC X S (fun i ↦ p.eval (f i)) := by
  induction p generalizing I with
  | input => exact hf
  | const c => exact PC.const _ _ _
  | op a p hp => exact (hp hf).prim a
  | pair p q hp hq => exact (hp hf).pair (hq hf)
  | comp p q hp hq => exact hp (hq hf)
  | branch t p q ht hp hq =>
    exact ((ht hf).eq (PC.const X S 1)).ite (hp hf) (hq hf)
  | loop n b z step hn hb hz hs =>
    have h₁ := hn hf
    have h₂ := hb hf
    have h₃ := hz hf
    refine PC.loop (fun i ↦ Program.iter step.eval (f i) (b.eval (f i)) (z.eval (f i)))
      h₁ (h₂.min h₃) h₂.bound ?_ ?_
    · intro i t _
      cases t <;> rw [Program.iter] <;> exact min_le_left _ _
    · intro J Y r lift t ht _ hv
      exact (lift h₂).min (hs ((lift hf).pair (ht.pair hv)))

theorem PT.counter (hf : PT x f) (hx : PC X S x) : PC X S f := by
  obtain ⟨p,hp⟩ := hf
  exact (hx.simulate p).congr hp

/-- In particular every program has a uniform output bound. -/
theorem Program.polynomial (p : Program) : ∃ k : ℕ, ∀ x : ℕ, p.eval x ≤ (x+2)^k := by
  have hx : PC (fun a : ℕ ↦ fun _ ↦ a) id id :=
    PC.read _ _ 0 (Within.val id)
  exact (hx.simulate p).bound

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PC.prim
#print axioms ExplicitRIP.Bounded.PC.simulate
#print axioms ExplicitRIP.Bounded.PT.counter
#print axioms ExplicitRIP.Bounded.Program.polynomial
