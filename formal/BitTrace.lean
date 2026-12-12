import BitSpace

/-! # Concatenating binary simulations with a uniform stack bound

Each segment bounds its own duration from above. Every prefix of the
actual computation, including prefixes inside a segment, has a defined
configuration whose stacks obey the same space bound.
-/

open Turing Function ExplicitRIP.Bounded
namespace ExplicitRIP.Tape

def Trace (F : FiniteMachine) (cost space : ℕ) (s u : Config F) : Prop :=
  ∃ t ≤ cost, (binary F).tick^[t] (some s) = some u ∧
    ∀ p ≤ t, ∃ y : Config F, (binary F).tick^[p] (some s) = some y ∧
      ∀ k, (y.stk k).length ≤ space

variable {F : FiniteMachine} {s u v : Config F} {m n B : ℕ}

private theorem no_restart (F : FiniteMachine) (t : ℕ) :
    (binary F).tick^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply',ih]; rfl

theorem Steps.trace (h : Steps F m s u)
    (hb : ∀ k, (s.stk k).length + m ≤ B) : Trace F m B s u := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t,ht,he,fun p hp ↦ ?_⟩
  cases e : (binary F).tick^[p] (some s) with
  | none =>
    rw [show t = (t-p)+p by omega,iterate_add_apply,e,no_restart] at he
    contradiction
  | some y =>
    exact ⟨y,rfl,fun k ↦ (growth e k).trans
      ((Nat.add_le_add_left (hp.trans ht) _).trans (hb k))⟩

theorem Trace.trans (h : Trace F m B s u) (g : Trace F n B u v) :
    Trace F (m+n) B s v := by
  obtain ⟨a,ha,he,hp⟩ := h
  obtain ⟨b,hb,hf,hq⟩ := g
  refine ⟨a+b,Nat.add_le_add ha hb,?_,fun p hle ↦ ?_⟩
  · rw [Nat.add_comm,iterate_add_apply,he]
    exact hf
  · by_cases e : p ≤ a
    · exact hp p e
    obtain ⟨w,hw,hk⟩ := hq (p-a) (by omega)
    refine ⟨w,?_,hk⟩
    rw [show p = (p-a)+a by omega,iterate_add_apply,he]
    exact hw

theorem Trace.bound (h : Trace F m B s u) (hm : m ≤ n) :
    Trace F n B s u := by
  obtain ⟨a,ha,he,hp⟩ := h
  exact ⟨a,ha.trans hm,he,hp⟩

end ExplicitRIP.Tape

#print axioms ExplicitRIP.Tape.Steps.trace
#print axioms ExplicitRIP.Tape.Trace.trans
