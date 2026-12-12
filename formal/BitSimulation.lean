import BitTrace
import BitArithmetic
import BitIO
import MinskyTableBounds

/-! # Polynomial time and logarithmic space for the binary simulator

One successful counter computation with t transitions has register
values bounded by the largest of its three inputs plus t. Write L for
the bit length of the sum of the inputs, t and 2. The simulator needs
at most (2 L + 5) t + 4 L + 5 transitions, including reading and
writing. Its temporary stacks as well as the counters are covered.
-/

open Turing Function ExplicitRIP.Bounded
namespace ExplicitRIP.Tape

variable {F : FiniteMachine} {n i j u t X L : ℕ} {a : Fin F.labels} {s : F.Bank}

private theorem bank_length (h : ∀ r, (s r).size ≤ L) (k : Key F) :
    (bank F s k).length ≤ L := by
  cases k with
  | none => exact Nat.zero_le _
  | some r => simpa [bank,digits,Nat.size_eq_bits_len] using h r

private theorem bits_bound
    (h : F.step^[u] (some (F.start,F.initial n i j)) = some (a,s))
    (hx : n+i+j+u ≤ X) : ∀ r, (s r).size ≤ X.size := by
  intro r
  have hr := FiniteMachine.register_bound h r
  exact Nat.size_le_size (by omega)

private theorem counter_trace
    (h : F.step^[u] (some (F.start,F.initial n i j)) = some (a,s))
    (hx : n+i+j+u ≤ X) (hl : 0 < X.size) :
    Trace F (u * (2*X.size+5)) (16*X.size)
      (cfg (.run F.start) (bank F (F.initial n i j))) (cfg (.run a) (bank F s)) := by
  induction u generalizing a s with
  | zero =>
    have hb := bits_bound h hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [Nat.zero_mul]
    apply (Steps.refl _).trace
    intro k
    have := bank_length hb k
    simp only [cfg]
    omega
  | succ u ih =>
    rw [iterate_succ_apply'] at h
    cases e : F.step^[u] (some (F.start,F.initial n i j)) with
    | none => rw [e] at h; cases h
    | some w =>
      obtain ⟨b,z⟩ := w
      rw [e] at h
      have hx' : n+i+j+u ≤ X := by omega
      have hb := bits_bound e hx'
      rw [Nat.succ_mul]
      apply (ih e hx').trans
      apply (instruction h X.size hb).trace
      intro k
      have := bank_length hb k
      simp only [cfg]
      omega

private theorem start_length (F : FiniteMachine) (n i j : ℕ) (k : Key F) :
    (((binary F).beginAt n i j).stk k).length ≤ n.size+i.size+j.size+3 := by
  cases k with
  | none =>
    simp [Machine.beginAt, TM2.init, binary, packet, word, digits, Nat.size_eq_bits_len]
    omega
  | some r => simp [Machine.beginAt, TM2.init, binary]

private theorem halt_step (h : F.code a = .halt) (s : F.Bank) :
    Steps F 1 (cfg (.run a) (bank F s)) (cfg .send (bank F s)) := by
  apply Steps.one
  simp [cfg,program,h,jump]

theorem simulation_cost {out : ℕ} (h : F.outputs n i j t out)
    (hx : n+i+j+t+2 = X) (hl : X.size = L) :
    (binary F).Executes n i j out (t * (2*L+5) + 4*L + 5) (16*L) := by
  subst L
  have hn : n.size ≤ X.size := Nat.size_le_size (by omega)
  have hi : i.size ≤ X.size := Nat.size_le_size (by omega)
  have hj : j.size ≤ X.size := Nat.size_le_size (by omega)
  have hL : 0 < X.size := Nat.size_pos.mpr (by omega)
  obtain ⟨a,s,hs,ha,rfl⟩ := h
  have hx' : n+i+j+t ≤ X := by omega
  have hb := bits_bound hs hx'
  have h₀ := (input_steps F n i j).trace (B := 16*X.size)
    (fun k ↦ by have := start_length F n i j k; omega)
  have h₁ := counter_trace hs hx' hL
  have h₂ := (halt_step ha s).trace (B := 16*X.size)
    (fun k ↦ by have := bank_length hb k; simp only [cfg]; omega)
  obtain ⟨z,hz,he,ho⟩ := output_steps F s
  have hsize := hb F.output
  have h₃ := hz.trace (B := 16*X.size)
    (fun k ↦ by have := bank_length hb k; simp only [cfg]; omega)
  obtain ⟨v,hv,hr,hp⟩ := (((h₀.trans h₁).trans h₂).trans h₃).bound
    (show _ ≤ t * (2*X.size+5) + 4*X.size + 5 by omega)
  exact ⟨v,hv,z,hr,he,ho,hp⟩

private theorem time_bound (hX : 2 ≤ X) (ht : t ≤ X) :
    t * (2*X.size+5) + 4*X.size + 5 ≤ X^16 := by
  have hs : X.size ≤ X := Nat.size_le.mpr (Nat.lt_two_pow_self)
  calc
    _ ≤ X * (2*X+5) + 4*X + 5 := by
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul ht (by omega)) (by omega)) 5
    _ ≤ X^2 * 16 := by nlinarith
    _ ≤ X^2 * X^14 := Nat.mul_le_mul_left _
      (le_trans (by decide : 16 ≤ 2^14) (Nat.pow_le_pow_left hX 14))
    _ = X^16 := (pow_add X 2 14).symm

theorem simulation : ∀ F : FiniteMachine, ∃ (P : Machine) (d : ℕ),
    ∀ n i j t out, F.outputs n i j t out →
      P.Executes n i j out ((n+i+j+t+2)^d) (d * (n+i+j+t+2).size) := by
  intro F
  refine ⟨binary F,16,fun n i j t out h ↦ ?_⟩
  obtain ⟨v,hv,z,hz⟩ := simulation_cost h rfl rfl
  exact ⟨v,hv.trans (time_bound (by omega) (by omega)),z,hz⟩

end ExplicitRIP.Tape

#print axioms ExplicitRIP.Tape.simulation_cost
#print axioms ExplicitRIP.Tape.simulation
