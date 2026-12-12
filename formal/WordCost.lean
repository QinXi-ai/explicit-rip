import WordQuery
import MinskyStatement
import MinskyTableFinite
import MinskyTableBounds

/-! # Quantitative guarantees for the finite register bank -/

open ExplicitRIP.Statement ExplicitRIP.RipSize.Algorithm ExplicitRIP.Bounded.Schedule

namespace ExplicitRIP.Bounded.Construction

theorem queries {p : Counter} {m : Machine} {k : ℕ}
    (hp : ∀ u : Request, (p.run u.tape).1 = reply u.n u.r u.c)
    (hw : Within Request.n (fun u ↦ (p.run u.tape).2))
    (hc : ∀ n i j : ℕ, ∃ t : ℕ, t ≤ (n+i+j+(p.run (input n i j)).2+2)^k ∧
      outputs m n i j t (p.run (input n i j)).1) :
    ∃ d : ℕ, ∀ n i j : ℕ, i ≤ 4*(n+1) → j ≤ n+2 →
      RunBound m.finite d n i j (reply n i j) := by
  have h₁ := ((Within.val Request.n).add Request.first).add Request.second
  obtain ⟨d,hd⟩ := ((h₁.add hw).add (Within.const Request.n 2)).pow k
  refine ⟨d,fun n i j hi hj ↦ ?_⟩
  let r : Request := ⟨n,i,j,hi,hj⟩
  obtain ⟨t,ht,he⟩ := hc n i j
  have eq : (p.run (input n i j)).1 = reply n i j := hp r
  rw [eq] at he
  have hh := (m.finite_outputs_iff n i j t _).mpr he
  exact ⟨t,ht.trans (hd r),hh,fun _ hu ↦ FiniteMachine.intermediate_sum hh hu⟩

theorem total_count (n d : ℕ) : (M n*n+3)*(n+2)^d ≤ (n+2)^(d+4) := by
  have hm := Nat.mul_le_mul_right n (rows_le n)
  have hs : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 2
  have ht : M n*n+3 ≤ (n+2)^4 := by
    calc
      _ ≤ 4*(n+2)^2 := by nlinarith
      _ ≤ (n+2)^2*(n+2)^2 := Nat.mul_le_mul_right _ hs
      _ = (n+2)^4 := by ring
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ht

theorem implement {P : FiniteMachine} {d : ℕ}
    (h : ∀ n i j : ℕ, i ≤ 4*(n+1) → j ≤ n+2 → RunBound P d n i j (reply n i j)) :
    Implementation P d M Slow.order shift table := by
  refine ⟨rows_le,fun n ↦ total_count n d,?_,?_,?_,?_,fun n ↦ ⟨shift_eq n,exact_entry n⟩⟩
  · intro n
    rw [← reply_rows n]
    exact h _ _ _ (Nat.zero_le _) (Nat.zero_le _)
  · intro n
    rw [← reply_order n]
    exact h _ _ _ (Nat.zero_le _) (by omega)
  · intro n
    rw [← reply_shift n]
    exact h _ _ _ (Nat.zero_le _) (by omega)
  · intro n i j
    rw [← reply_entry]
    exact h _ _ _ (i.isLt.trans_le (rows_le n)) (by omega)

end ExplicitRIP.Bounded.Construction

#print axioms ExplicitRIP.Bounded.Construction.queries
#print axioms ExplicitRIP.Bounded.Construction.total_count
#print axioms ExplicitRIP.Bounded.Construction.implement
