import CounterMachine
import MinskyRepeat

/-! # Translating counter expressions to register blocks

The map ρ is a layout at compile time. A read instruction emits a copy
from the literal register ρ k. The expression for dropping two bindings
changes the layout alone. Inside a loop the two new bindings are the
index and current value, in that order.
-/

namespace ExplicitRIP.Bounded.Counter

def emitBlock : Counter → Store → ℕ → Block
  | .zero, _, _ => .skip
  | .read k, ρ, b => .copy (ρ k) b (b+1)
  | .inc p, ρ, b => .seq (emitBlock p ρ b) (.inc b)
  | .dec p, ρ, b => .seq (emitBlock p ρ b) (.dec b)
  | .up p, ρ, b => emitBlock p (fun k ↦ ρ (k+2)) b
  | .ifZero t p q, ρ, b =>
    .seq (emitBlock t ρ b) (.cond b (emitBlock p ρ b) (.seq (.clear b) (emitBlock q ρ b)))
  | .loop n z p, ρ, b =>
    .boundedLoop b (emitBlock n ρ b) (emitBlock z ρ (b+1))
      (emitBlock p (push ρ (b+2) (b+1)) (b+3))

/-- This multiplier depends solely on the finite source expression. -/
def factor : Counter → ℕ
  | .zero => 1
  | .read _ => 5
  | .inc p | .dec p | .up p => factor p + 1
  | .ifZero t p q => factor t + factor p + factor q + 1
  | .loop n z p => factor n + factor z + factor p + 6

/-- Only the destination register may change at the boundary of a call. -/
def Simulates (p : Counter) : Prop :=
  ∀ (ρ : Store) (b : ℕ), (∀ k, ρ k < b) → ∀ s, Clean s b →
    Block.Costs (p.emitBlock ρ b) s (put s b (p.run (s ∘ ρ)).1)
      (p.factor * (p.run (s ∘ ρ)).2)

variable {p q test count init : Counter}

private lemma clear_test {s : Registers} {b : ℕ} (hs : Clean s b) (v : ℕ) :
    Block.Exec (.clear b) (decAt (put s b v) b) (v-1+1) s := by
  have h := Block.exec_clear (decAt (put s b v) b) b
  rw [show decAt (put s b v) b b = v-1 by simp [decAt],
    show put (decAt (put s b v) b) b 0 = s by simp [decAt,hs.reset]] at h
  exact h

theorem Simulates.branch (ht : Simulates test) (hp : Simulates p) (hq : Simulates q) :
    Simulates (.ifZero test p q) := by
  intro ρ b hρ s hs
  obtain ⟨t,he,htc⟩ := ht ρ b hρ s hs
  have hval := test.output_le (s ∘ ρ)
  simp only [emitBlock, run, factor]
  by_cases h : (test.run (s ∘ ρ)).1 = 0
  · rw [h, hs.reset] at he
    obtain ⟨u,hu,huc⟩ := hp ρ b hρ s hs
    simp only [ite_eq_left h]
    refine ⟨_, he.seq (.condZero (hs b (Nat.le_refl _)) hu), ?_⟩
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  · obtain ⟨v,hv,hvc⟩ := hq ρ b hρ s hs
    simp only [ite_eq_right h]
    refine ⟨_, he.seq (.condPos (by rw [put_same]; omega) ((clear_test hs _).seq hv)), ?_⟩
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

private lemma pushed {ρ : Store} {b : ℕ} (hρ : ∀ k, ρ k < b) :
    ∀ k, push ρ (b+2) (b+1) k < b+3 := by
  intro k
  cases k with
  | zero => simp [push]
  | succ k => cases k with
    | zero => simp [push]
    | succ k => exact Nat.lt_trans (hρ k) (by omega)

private lemma frame_env {ρ : Store} {b : ℕ} (hρ : ∀ k, ρ k < b) (s : Registers)
    (n v i : ℕ) :
    Block.frame s b n v i ∘ push ρ (b+2) (b+1) = push (s ∘ ρ) i v := by
  funext k
  cases k with
  | zero => exact Block.frame_index _ _ _ _ _
  | succ k => cases k with
    | zero => exact Block.frame_value _ _ _ _ _
    | succ k => exact Block.frame_lower _ _ _ _ _ _ (hρ k)

private def schedule (hp : Simulates p) {ρ : Store} {s : Registers} {b : ℕ}
    (hρ : ∀ k, ρ k < b) (hs : Clean s b) (z : ℕ) :
    Block.Schedule s b (p.emitBlock (push ρ (b+2) (b+1)) (b+3)) p.factor where
  value i := (steps p.run (s ∘ ρ) z i).1
  work i := (steps p.run (s ∘ ρ) z i).2
  charge i := (p.run (push (s ∘ ρ) i (steps p.run (s ∘ ρ) z i).1)).2
  start := rfl
  next _ := rfl
  bound i := p.output_le _
  run n i := by
    have h := hp _ _ (pushed hρ) _
      (Block.frame_clean hs n (steps p.run (s ∘ ρ) z i).1 i)
    rw [frame_env hρ] at h
    exact h

theorem Simulates.loop (hn : Simulates count) (hz : Simulates init) (hp : Simulates p) :
    Simulates (.loop count init p) := by
  intro ρ b hρ s hs
  have hinit := hz ρ (b+1) (fun i ↦ Nat.lt_succ_of_lt (hρ i)) _
    (hs.write (count.run (s ∘ ρ)).1)
  have e : put s b (count.run (s ∘ ρ)).1 ∘ ρ = s ∘ ρ := by
    funext i
    exact put_other _ _ (Nat.ne_of_lt (hρ i))
  rw [e] at hinit
  exact Block.exec_boundedLoop (schedule hp hρ hs (init.run (s ∘ ρ)).1) hs
    (count.output_le (s ∘ ρ)) (init.output_le (s ∘ ρ)) (hn ρ b hρ s hs) hinit

theorem simulates (p : Counter) : Simulates p := by
  induction p with
  | zero =>
    intro ρ b _ s hs
    simp only [run, emitBlock, factor, hs.reset]
    exact ⟨_, .skip s, Nat.zero_le _⟩
  | read k =>
    intro ρ b hρ s hs
    have h := hρ k
    refine ⟨_, Block.exec_copy s (Nat.ne_of_lt h) (show ρ k ≠ b+1 by omega)
      (by omega) (hs b (Nat.le_refl _)) (hs (b+1) (by omega)), ?_⟩
    simp only [factor, run, Function.comp_apply]
    omega
  | inc p hp =>
    intro ρ b hρ s hs
    obtain ⟨t,he,ht⟩ := hp ρ b hρ s hs
    have hh := he.seq (.inc _ b)
    simp only [incAt,put_same,put_put] at hh
    refine ⟨_, hh, ?_⟩
    simp only [factor,run,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  | dec p hp =>
    intro ρ b hρ s hs
    obtain ⟨t,he,ht⟩ := hp ρ b hρ s hs
    have hh := he.seq (.dec _ b)
    simp only [decAt,put_same,put_put] at hh
    refine ⟨_, hh, ?_⟩
    simp only [factor,run,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  | up p hp =>
    intro ρ b hρ s hs
    obtain ⟨t,he,ht⟩ := hp (fun k ↦ ρ (k+2)) b (fun k ↦ hρ (k+2)) s hs
    refine ⟨_, he, ?_⟩
    change t ≤ (p.factor+1) * ((p.run (s ∘ fun k ↦ ρ (k+2))).2+1)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega
  | ifZero _ _ _ ht hp hq => exact ht.branch hp hq
  | loop _ _ _ hn hz hp => exact hn.loop hz hp

end ExplicitRIP.Bounded.Counter

#print axioms ExplicitRIP.Bounded.Counter.emitBlock
#print axioms ExplicitRIP.Bounded.Counter.Simulates.branch
#print axioms ExplicitRIP.Bounded.Counter.Simulates.loop
#print axioms ExplicitRIP.Bounded.Counter.simulates
