import BitStatement
import MinskyRowsStatement

/-! # Binary query bounds for both prescriptions

All headers and valid entry queries obey one common input bound.
If the counter time exponent is d and the simulation exponent is b,
we can take (d + 5) b both for the bit time exponent and for the
multiplier of the binary input length in the space bound.
-/

namespace ExplicitRIP.Statement

private theorem query_size {n i j t d : ℕ} (hi : i ≤ 4*(n+1)) (hj : j ≤ (n+2)^2)
    (ht : t ≤ (n+2)^d) : n+i+j+t+2 ≤ (n+2)^(d+5) := by
  have h₁ : n+2 ≤ (n+2)^(d+2) := Nat.le_self_pow (by omega) _
  have h₂ : (n+2)^2 ≤ (n+2)^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₃ : (n+2)^d ≤ (n+2)^(d+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₄ : 7 ≤ (n+2)^3 := le_trans (by decide : 7 ≤ 2^3)
    (Nat.pow_le_pow_left (by omega) 3)
  calc
    _ ≤ (n+2)^(d+2) * 7 := by omega
    _ ≤ (n+2)^(d+2) * (n+2)^3 := Nat.mul_le_mul_left _ h₄
    _ = (n+2)^(d+5) := (pow_add _ (d+2) 3).symm

private theorem query_space {y n d b : ℕ} (h : y ≤ (n+2)^(d+5)) :
    b * y.size ≤ ((d+5)*b) * (n+2).size := by
  have h' : y.size ≤ (n+2).size * (d+5) := by
    rw [Nat.size_le, pow_mul]
    exact h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_size_self _) (by omega))
  rw [Nat.mul_comm (d+5), Nat.mul_assoc, Nat.mul_comm (d+5)]
  exact Nat.mul_le_mul_left _ h'

private theorem query {F : Bounded.FiniteMachine} {P : Tape.Machine} {b d n i j out : ℕ}
    (hc : ∀ n i j t out, F.outputs n i j t out →
      P.Executes n i j out ((n+i+j+t+2)^b) (b * (n+i+j+t+2).size))
    (hi : i ≤ 4*(n+1)) (hj : j ≤ (n+2)^2)
    (h : RunBound F d n i j out) : P.Run ((d+5)*b) n i j out := by
  obtain ⟨t,ht,he,_⟩ := h
  have hs := query_size hi hj ht
  obtain ⟨v,hv,z,hz,hl,hout,hp⟩ := hc n i j t out he
  have htime : v ≤ (n+2)^((d+5)*b) := by
    rw [pow_mul]
    exact hv.trans (Nat.pow_le_pow_left hs _)
  refine ⟨v,htime,z,hz,hl,hout,fun u hu ↦ ?_⟩
  obtain ⟨w,hw,hw'⟩ := hp u hu
  exact ⟨w,hw,fun k ↦ (hw' k).trans (query_space hs)⟩

private theorem charge {n count d : ℕ} (a : ℕ) (h : count * (n+2)^d ≤ (n+2)^(d+4)) :
    count * (n+2)^a ≤ (n+2)^(a+4) := by
  rw [pow_add, Nat.mul_comm ((n+2)^d)] at h
  rw [pow_add, Nat.mul_comm ((n+2)^a)]
  exact Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega)))

theorem bit_of_counter
    (hsim : ∀ F : Bounded.FiniteMachine, ∃ (P : Tape.Machine) (d : ℕ),
      ∀ n i j t out, F.outputs n i j t out →
        P.Executes n i j out ((n+i+j+t+2)^d) (d * (n+i+j+t+2).size))
    (h : MachineGoal) : BitGoal := by
  obtain ⟨hg,F,d,M,K,w,s,C,hC,him,hg'⟩ := h
  obtain ⟨P,b,hc⟩ := hsim F
  refine ⟨hg,P,(d+5)*b,M,K,w,s,C,hC,hg',fun n ↦ ⟨him.size n,charge _ (him.total n)⟩,
    fun n ↦ query hc (Nat.zero_le _) (Nat.zero_le _) (him.rows n),
    fun n ↦ query hc (Nat.zero_le _) ?_ (him.order n),
    fun n ↦ query hc (Nat.zero_le _) ?_ (him.scale n),?_,him.dyadic⟩
  · exact Nat.pow_pos (by omega)
  · exact le_trans (by omega : 2 ≤ n+2) (Nat.le_self_pow (by decide) _)
  · intro n i j
    exact query hc (i.isLt.trans_le (him.size n))
      ((show j.val ≤ n+2 by omega).trans (Nat.le_self_pow (by decide) _)) (him.entries n i j)

theorem bit_rows_of_counter
    (hsim : ∀ F : Bounded.FiniteMachine, ∃ (P : Tape.Machine) (d : ℕ),
      ∀ n i j t out, F.outputs n i j t out →
        P.Executes n i j out ((n+i+j+t+2)^d) (d * (n+i+j+t+2).size))
    (h : RowsGoal) : BitRowsGoal := by
  obtain ⟨hg,F,d,N,K,s,C,hC,him,hg'⟩ := h
  obtain ⟨P,b,hc⟩ := hsim F
  refine ⟨hg,P,(d+5)*b,N,K,s,C,hC,hg',fun m ↦ ⟨him.size m,charge _ (him.total m)⟩,
    fun m ↦ query hc (Nat.zero_le _) (Nat.zero_le _) (him.columns m),
    fun m ↦ query hc (Nat.zero_le _) (Nat.pow_pos (by omega)) (him.order m),?_⟩
  intro m i j
  exact query hc (by omega)
    ((j.isLt.trans_le (him.size m)).le.trans (Nat.pow_le_pow_left (by omega) _))
    (him.entries m i j)

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.bit_of_counter
#print axioms ExplicitRIP.Statement.bit_rows_of_counter
