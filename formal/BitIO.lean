import BitProgram

/-! # Reading and writing the binary request in Mathlib's TM2 model

Popping a most-significant-first word onto a register reverses the digits.
The delimiter costs one transition, including when the number is zero.
Sending the answer reverses the digits again and ends with a halt.
-/

open Turing Function ExplicitRIP.Bounded
namespace ExplicitRIP.Tape

variable {F : FiniteMachine}

private theorem receive_digits (q a : Label F) (r : Fin F.slots)
    (h : program F q = receive r q a) (s : Stacks F) (xs : List Bool) (l : List Symbol) :
    Steps F (xs.length+1)
      (cfg q (update s none (xs.map some ++ (none :: l))))
      (cfg a (update (update s (some r) ((xs.map some).reverse ++ s (some r))) none l)) := by
  induction xs generalizing s with
  | nil =>
    apply Steps.one
    simp [cfg, h, receive, readTop, jump]
  | cons b xs ih =>
    let s' := update s (some r) (some b :: s (some r))
    have step : Steps F 1
        (cfg q (update s none ((b :: xs).map some ++ (none :: l))))
        (cfg q (update s' none (xs.map some ++ (none :: l)))) := by
      apply Steps.one
      simp [cfg, h, receive, readTop, jump, s', update_comm (show none ≠ some r by simp)]
    have run := step.trans (ih s')
    simp only [s', update_self, update_idem] at run
    simp only [List.length_cons, List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact run.mono (by omega)

private theorem receive_word (q a : Label F) (r : Fin F.slots)
    (h : program F q = receive r q a) (s : Stacks F) (hs : s (some r) = [])
    (n : ℕ) (l : List Symbol) :
    Steps F (n.size+1)
      (cfg q (update s none (word n ++ (none :: l))))
      (cfg a (update (update s (some r) (digits n)) none l)) := by
  simpa [word, digits, List.map_reverse, Nat.size_eq_bits_len, hs] using
    receive_digits q a r h s n.bits.reverse l

theorem input_steps (F : FiniteMachine) (n i j : ℕ) :
    Steps F (n.size+i.size+j.size+3) ((binary F).beginAt n i j)
      (cfg (.run F.start) (bank F (F.initial n i j))) := by
  let s₀ : Stacks F := fun _ ↦ []
  let s₁ := update s₀ (some F.output) (digits n)
  let s₂ := update s₁ (some (r1 F)) (digits i)
  have h₁ := receive_word .loadX .loadR F.output rfl s₀ rfl n
    (word i ++ (none :: (word j ++ [none])))
  have h₂ := receive_word .loadR .loadC (r1 F) rfl s₁
    (by simp [s₁, s₀, r1, FiniteMachine.output, Fin.ext_iff]) i
    (word j ++ [none])
  have h₃ := receive_word .loadC (.run F.start) (r2 F) rfl s₂
    (by simp [s₂, s₁, s₀, r1, r2, FiniteMachine.output, Fin.ext_iff]) j []
  have final : update (update s₂ (some (r2 F)) (digits j)) none [] =
      bank F (F.initial n i j) := by
    funext k
    cases k with
    | none => simp [bank]
    | some r =>
      obtain ⟨u, hu⟩ := r
      rcases u with _ | _ | _ | u <;>
        simp [s₂, s₁, s₀, r1, r2, FiniteMachine.output, Fin.ext_iff,
          bank, FiniteMachine.initial, digits]
  rw [final] at h₃
  exact ((h₁.trans h₂).trans h₃).mono (by omega)

private theorem send_digits (s : Stacks F) (xs : List Bool)
    (hs : s (some F.output) = xs.map some) :
    ∃ z : Config F, Steps F (xs.length+1) (cfg .send s) z ∧
      z.l = none ∧ z.stk none = (xs.map some).reverse ++ s none := by
  induction xs generalizing s with
  | nil =>
    refine ⟨⟨none, none, update s (some F.output) []⟩, ?_, rfl, ?_⟩
    · apply Steps.one
      simp [cfg, program, readTop, hs]
    · simp
  | cons b xs ih =>
    let s' := update (update s (some F.output) (xs.map some)) none (some b :: s none)
    have step : Steps F 1 (cfg .send s) (cfg .send s') := by
      apply Steps.one
      simp [cfg, program, readTop, jump, hs, s']
    obtain ⟨z,run,halt,out⟩ := ih s' (by simp [s'])
    refine ⟨z, (step.trans run).mono (by simp; omega), halt, ?_⟩
    simpa [s', List.append_assoc] using out

theorem output_steps (F : FiniteMachine) (s : F.Bank) :
    ∃ z : Config F, Steps F ((s F.output).size+1) (cfg .send (bank F s)) z ∧
      z.l = none ∧ z.stk none = word (s F.output) := by
  simpa [bank, Nat.size_eq_bits_len, word, digits] using
    send_digits (bank F s) (s F.output).bits rfl

end ExplicitRIP.Tape

#print axioms ExplicitRIP.Tape.input_steps
#print axioms ExplicitRIP.Tape.output_steps
