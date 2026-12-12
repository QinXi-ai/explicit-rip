import MinskyTableLayout

/-! # Exact step counts for the emitted finite instruction table -/

namespace ExplicitRIP.Bounded

namespace Machine

def Segment (M : Machine) (a : ℕ) (ops : List Instruction) : Prop :=
  ∃ l r : List Instruction, l.length = a ∧ M.code = l ++ (ops ++ r)

namespace Segment

variable {M : Machine} {a : ℕ} {x : Instruction} {l r : List Instruction}

theorem head (h : M.Segment a (x :: l)) : M.code[a]? = some x := by
  obtain ⟨p,q,rfl,e⟩ := h
  rw [e,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem tail (h : M.Segment a (x :: l)) : M.Segment (a+1) l := by
  obtain ⟨p,q,rfl,e⟩ := h
  exact ⟨p ++ [x],q,by simp,by simp [e]⟩

theorem append (h : M.Segment a (l ++ r)) :
    M.Segment a l ∧ M.Segment (a+l.length) r := by
  obtain ⟨p,q,rfl,e⟩ := h
  exact ⟨⟨p,r ++ q,rfl,by simp [e]⟩,⟨p ++ l,q,List.length_append,by simp [e]⟩⟩

end Segment
end Machine

namespace Block

variable {p : Block} {s u : Registers} {t : ℕ}

/-- In any surrounding table, execution of a segment ends at its specified
continuation. No transition follows the continuation inside this lemma. -/
theorem execute {M : Machine} {a e : ℕ} (h : p.Exec s t u)
    (hm : M.Segment a (p.emit a e)) : M.Steps (p.entry a e) s t e u := by
  induction h generalizing a e with
  | skip s => exact Machine.Steps.refl M e s
  | inc s r =>
    rw [emit] at hm
    exact Machine.Steps.inc s hm.head
  | dec s r =>
    rw [emit] at hm
    rcases Nat.eq_zero_or_pos (s r) with h|h
    · rw [decAt_zero h]
      exact Machine.Steps.decZero hm.head h
    · exact Machine.Steps.decPos hm.head h
  | seq _ _ hp hq =>
    rw [emit] at hm
    obtain ⟨hl,hr⟩ := hm.append
    rw [emit_length] at hr
    exact (hp hl).trans (hq hr)
  | condZero hz _ hp =>
    rw [emit] at hm
    exact (Machine.Steps.decZero hm.head hz).trans (hp hm.tail.append.1)
  | condPos hz _ hq =>
    rw [emit] at hm
    have hr := hm.tail.append.2
    rw [emit_length] at hr
    exact (Machine.Steps.decPos hm.head hz).trans (hq hr)
  | repZero hz =>
    rw [emit] at hm
    exact Machine.Steps.decZero hm.head hz
  | repPos hz _ _ hp hh =>
    have ht := hh hm
    rw [emit] at hm
    exact ((Machine.Steps.decPos hm.head hz).trans (hp hm.tail)).trans ht

theorem machine_steps (h : p.Exec s t u) : p.machine.Steps 0 s t p.span u := by
  have hm : p.machine.Segment 0 (p.emit 0 p.span) := ⟨[],[.halt],rfl,rfl⟩
  have he := execute h hm
  rw [show p.entry 0 p.span = 0 from by simpa using p.entry_end 0] at he
  exact he

theorem realize (h : p.Exec s t u) :
    ∃ b, p.machine.Steps 0 s t b u ∧ p.machine.code[b]? = some .halt :=
  ⟨p.span,machine_steps h,p.machine_halt⟩

end Block
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Block.execute
#print axioms ExplicitRIP.Bounded.Block.machine_steps
#print axioms ExplicitRIP.Bounded.Block.realize
