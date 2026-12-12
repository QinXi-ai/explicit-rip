import MinskyBlock

/-!
# Continuation addresses for structured counter blocks

A sequence shares a boundary address. Empty subblocks take no steps
and use their continuation as the entry address. Every loop body
returns directly to its own decrement-and-branch instruction.
-/

namespace ExplicitRIP.Bounded.Block

def span : Block → ℕ
  | .skip => 0
  | .inc _ | .dec _ => 1
  | .seq p q => p.span + q.span
  | .cond _ p q => 1 + p.span + q.span
  | .rep _ p => 1 + p.span

def entry : Block → ℕ → ℕ → ℕ
  | .skip, _, e => e
  | .seq p q, a, e => p.entry a (q.entry (a+p.span) e)
  | _, a, _ => a

def emit : Block → ℕ → ℕ → List Instruction
  | .skip, _, _ => []
  | .inc r, _, e => [.inc r e]
  | .dec r, _, e => [.dec r e e]
  | .seq p q, a, e =>
    p.emit a (q.entry (a+p.span) e) ++ q.emit (a+p.span) e
  | .cond r p q, a, e =>
    .dec r (p.entry (a+1) e) (q.entry (a+1+p.span) e) ::
      (p.emit (a+1) e ++ q.emit (a+1+p.span) e)
  | .rep r p, a, e => .dec r e (p.entry (a+1) a) :: p.emit (a+1) a

theorem emit_length (p : Block) (a e : ℕ) : (p.emit a e).length = p.span := by
  induction p generalizing a e <;>
    simp only [emit,span,List.length_nil,List.length_cons,List.length_append, *] <;> omega

theorem entry_end (p : Block) (a : ℕ) : p.entry a (a+p.span) = a := by
  induction p generalizing a with
  | seq p q hp hq => rw [entry,span,← Nat.add_assoc,hq,hp]
  | _ => rfl

theorem entry_lt (p : Block) {a e N : ℕ} (ha : a+p.span < N) (he : e < N) :
    p.entry a e < N := by
  induction p generalizing a e with
  | seq p q hp hq =>
    rw [span] at ha
    exact hp (by omega) (hq (by omega) he)
  | _ => simp only [entry]; omega

theorem emit_valid (p : Block) {a e N : ℕ} (ha : a+p.span < N) (he : e < N)
    {op : Instruction} (h : op ∈ p.emit a e) : op.Valid N := by
  induction p generalizing a e with
  | skip => simp [emit] at h
  | inc r =>
    simp only [emit,List.mem_singleton] at h
    subst op
    exact he
  | dec r =>
    simp only [emit,List.mem_singleton] at h
    subst op
    exact ⟨he,he⟩
  | seq p q hp hq =>
    rw [span] at ha
    rw [emit,List.mem_append] at h
    rcases h with h|h
    · exact hp (by omega) (q.entry_lt (by omega) he) h
    · exact hq (by omega) he h
  | cond r p q hp hq =>
    rw [span] at ha
    rw [emit,List.mem_cons,List.mem_append] at h
    rcases h with rfl|h|h
    · exact ⟨p.entry_lt (by omega) he,q.entry_lt (by omega) he⟩
    · exact hp (by omega) he h
    · exact hq (by omega) he h
  | rep r p hp =>
    rw [span] at ha
    rw [emit,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨he,p.entry_lt (by omega) (by omega)⟩
    · exact hp (by omega) (by omega) h

/-- One terminal instruction follows the outer block. -/
def machine (p : Block) : Machine where
  code := p.emit 0 p.span ++ [.halt]
  nonempty := by simp
  valid := by
    intro op h
    rw [List.length_append,emit_length,List.length_singleton]
    rw [List.mem_append,List.mem_singleton] at h
    rcases h with h|rfl
    · exact p.emit_valid (by omega) (by omega) h
    · trivial

theorem machine_length (p : Block) : p.machine.code.length = p.span + 1 := by
  simp only [machine,List.length_append,emit_length,List.length_singleton]

theorem machine_halt (p : Block) : p.machine.code[p.span]? = some .halt := by
  change (p.emit 0 p.span ++ [Instruction.halt])[p.span]? = _
  rw [List.getElem?_append_right (by rw [emit_length]),emit_length,Nat.sub_self]
  rfl

end ExplicitRIP.Bounded.Block

#print axioms ExplicitRIP.Bounded.Block.emit_valid
#print axioms ExplicitRIP.Bounded.Block.machine_length
#print axioms ExplicitRIP.Bounded.Block.machine_halt
