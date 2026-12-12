import BitProgram

/-! # Binary simulation of a single register-machine step

A carry or borrow skips a run of like digits by keeping one marker for
each skipped digit on the scratch stack. The induction is relative to
an arbitrary scratch suffix. It stops at the restore label just before
that suffix would be touched.
-/

open Turing Function ExplicitRIP.Bounded

namespace ExplicitRIP.Tape

variable {F : FiniteMachine} (w : Stacks F) (r : Fin F.slots) (a : Fin F.labels)

private def layout (d z : List Symbol) : Stacks F :=
  update (update w none z) (some r) d

variable (d z : List Symbol)

@[local simp] private theorem layout_reg : layout w r d z (some r) = d := by
  simp [layout]

@[local simp] private theorem layout_tmp : layout w r d z none = z := by
  simp [layout]

@[local simp] private theorem layout_reg_set (e : List Symbol) :
    update (layout w r d z) (some r) e = layout w r e z := by
  simp [layout]

@[local simp] private theorem layout_tmp_set (y : List Symbol) :
    update (layout w r d z) none y = layout w r d y := by
  unfold layout
  rw [update_comm (show some r ≠ none by simp), update_idem]

private theorem restore_digit (b : Bool) :
    Steps F 1 (cfg (.restore r a b) (layout w r d (some false :: z)))
      (cfg (.restore r a b) (layout w r (some b :: d) z)) := by
  apply Steps.one
  simp [cfg, program, jump, readTop]

private theorem restore_done (b : Bool) :
    Steps F 1 (cfg (.restore r a b) (layout w r d []))
      (cfg (.run a) (layout w r d [])) := by
  apply Steps.one
  simp [cfg, program, jump, readTop]

private theorem digits_nonempty (n : ℕ) (hn : n ≠ 0) : ((digits n).head?).join.isSome := by
  induction n using Nat.binaryRec' with
  | zero => exact (hn rfl).elim
  | bit b n h _ =>
    unfold digits
    rw [Nat.bits_append_bit n b h]
    rfl

private theorem digits_even (n : ℕ) (hn : n ≠ 0) :
    digits (2*n) = some false :: digits n := by
  simp [digits, hn]

private theorem digits_odd (n : ℕ) :
    digits (2*n+1) = some true :: digits n := by
  simp [digits]

private theorem carry_steps (n : ℕ) :
    Steps F (2*n.size+1) (cfg (.carry r a) (layout w r (digits n) z))
      (cfg (.restore r a false) (layout w r (digits (n+1)) z)) := by
  induction n using Nat.binaryRec' generalizing z with
  | zero =>
    apply Steps.one
    simp [cfg, program, jump, readTop, digits]
  | bit b n h ih =>
    rw [Nat.size_bit (Nat.bit_ne_zero_iff.mpr h)]
    cases b with
    | false =>
      have hn : n ≠ 0 := by simpa using h
      rw [Nat.bit_false_apply, digits_even n hn, digits_odd]
      refine (Steps.one ?_).mono (by omega)
      simp [cfg, program, jump, readTop]
    | true =>
      rw [Nat.bit_true_apply, show 2*n+1+1 = 2*(n+1) by omega,
          digits_odd, digits_even (n+1) (by omega)]
      refine ((Steps.one ?_).trans ((ih (some false :: z)).trans
        (restore_digit w r a _ z false))).mono (by omega)
      simp [cfg, program, jump, readTop]

private theorem borrow_steps (n : ℕ) (hn : n ≠ 0) :
    Steps F (2*n.size+1) (cfg (.borrow r a) (layout w r (digits n) z))
      (cfg (.restore r a true) (layout w r (digits (n-1)) z)) := by
  induction n using Nat.binaryRec' generalizing z with
  | zero => exact (hn rfl).elim
  | bit b n _ ih =>
    rw [Nat.size_bit hn]
    cases b with
    | false =>
      rw [Nat.bit_false_apply] at hn ⊢
      have h : n ≠ 0 := by omega
      rw [show 2*n-1 = 2*(n-1)+1 by omega, digits_even n h, digits_odd]
      refine ((Steps.one ?_).trans ((ih (some false :: z) h).trans
        (restore_digit w r a _ z true))).mono (by omega)
      simp [cfg, program, jump, readTop]
    | true =>
      rw [Nat.bit_true_apply, Nat.add_sub_cancel, digits_odd]
      refine (Steps.one ?_).mono (by omega)
      by_cases h : n = 0
      · subst n
        simp [cfg, program, jump, readTop, digits]
      · rw [digits_even n h]
        simp [cfg, program, jump, readTop, digits_nonempty n h]

private theorem layout_bank (s : F.Bank) :
    layout (bank F s) r (digits (s r)) [] = bank F s := by
  funext k
  cases k with
  | none => simp [bank]
  | some i =>
    by_cases h : i = r
    · subst i
      simp [bank]
    · simp [layout, bank, h]

private theorem layout_set (s : F.Bank) (n : ℕ) :
    layout (bank F s) r (digits n) [] = bank F (FiniteMachine.set s r n) := by
  funext k
  cases k with
  | none => simp [bank]
  | some i =>
    by_cases h : i = r
    · subst i
      simp [bank, FiniteMachine.set]
    · have hv : i.val ≠ r.val := fun e ↦ h (Fin.ext e)
      simp [layout, bank, FiniteMachine.set, h, hv]

/-- A nonhalting transition on the finite bank takes at most twice
the maximum register width plus five binary-machine steps. -/
theorem instruction {F : FiniteMachine} {a b : Fin F.labels}
    {s u : F.Bank} (h : F.step (some (a,s)) = some (b,u))
    (B : ℕ) (hs : ∀ r, (s r).size ≤ B) :
    Steps F (2*B+5) (cfg (.run a) (bank F s)) (cfg (.run b) (bank F u)) := by
  cases hc : F.code a with
  | halt => simp [FiniteMachine.step, hc] at h
  | inc r c =>
    simp [FiniteMachine.step, hc] at h
    obtain ⟨rfl,rfl⟩ := h
    have step := (carry_steps (bank F s) r c [] (s r)).trans
      (restore_done (bank F s) r c _ false)
    rw [layout_bank, layout_set] at step
    refine ((Steps.one ?_).trans step).mono (by have := hs r; omega)
    simp [cfg, program, jump, hc]
  | dec r z c =>
    by_cases hn : s r = 0
    · simp [FiniteMachine.step, hc, hn] at h
      obtain ⟨rfl,rfl⟩ := h
      refine (Steps.one ?_).mono (by omega)
      simp [cfg, program, jump, hc, readTop, bank, hn, digits]
    · simp [FiniteMachine.step, hc, hn] at h
      obtain ⟨rfl,rfl⟩ := h
      have step := (borrow_steps (bank F s) r c [] (s r) hn).trans
        (restore_done (bank F s) r c _ true)
      rw [layout_bank, layout_set] at step
      refine ((Steps.one ?_).trans step).mono (by have := hs r; omega)
      simp [cfg, program, jump, hc, readTop, bank, digits_nonempty (s r) hn]

end ExplicitRIP.Tape

#print axioms ExplicitRIP.Tape.instruction
