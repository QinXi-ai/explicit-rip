import NumericCompiler
import NumericDigits
import WordQuery

/-! # Uniform numerical queries for the prescribed-column construction

The extra addresses are above all valid rows. The number of columns,
the precision and the bit index determine each magnitude bit. The
same machine still supplies the exact sign for each matrix entry.
-/

open ExplicitRIP.Bounded ExplicitRIP.Bounded.Construction
open ExplicitRIP.Bounded.Schedule ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Statement

noncomputable def numericReply (n r c : ℕ) : ℕ :=
  if 4*(n+1) < r then
    if shift n + c = r - (4*(n+1)+1) then 1 else 0
  else reply n r c

theorem numericQuery {I : Type} {x n r c : I → ℕ} (hn : PT x n) (hr : PT x r) (hc : PT x c) :
    PT x (fun i ↦ numericReply (n i) (r i) (c i)) := by
  have hs : PT x (fun i ↦ shift (n i)) := (countRows hn).log.div (PT.const x 2)
  have hm := envelope hn
  have hb := ((hs.add hc).eq (hr.sub (hm.add (PT.const x 1)))).test
  exact (hm.lt hr).ite hb (Construction.query hn hr hc)

theorem numeric_answer : NumericGoal := by
  obtain ⟨P,a,h⟩ := ternary (f := numericReply) numericQuery
  have ordinary (n r c : ℕ) (hr : r ≤ 4*(n+1)) (hc : c ≤ n+2) :
      P.Run a n r c (reply n r c) := by
    have he := h n n r c le_rfl (by omega) hc
    rw [numericReply, ite_eq_right (not_lt.mpr hr)] at he
    exact he
  obtain ⟨C,hC,hg⟩ := Construction.guarantee
  refine ⟨by norm_num,P,a,M,Slow.order,shift,table,(fun n ↦ magnitude (shift n)),C,hC,hg,
    fun n ↦ ⟨rows_le n,shift_eq n⟩,?_,?_,?_,?_,?_⟩
  · intro n
    rw [← reply_rows]
    exact ordinary n _ _ (Nat.zero_le _) (Nat.zero_le _)
  · intro n
    rw [← reply_order]
    exact ordinary n _ _ (Nat.zero_le _) (by omega)
  · intro n
    rw [← reply_shift]
    exact ordinary n _ _ (Nat.zero_le _) (by omega)
  · intro n i j
    rw [← reply_entry]
    exact ordinary n _ _ (i.isLt.trans_le (rows_le n)) (by omega)
  · intro n p
    refine ⟨numeric_count (rows_le n) a p,?_,?_⟩
    · intro k
      have he := h (n+p) n (4*(n+1)+p+1) k.val (by omega) (by omega) (by omega)
      have hc : 4*(n+1)+p+1 - (4*(n+1)+1) = p := by omega
      simpa only [numericReply, ite_eq_left (show 4*(n+1) < 4*(n+1)+p+1 by omega),
        hc, magnitude, decide_eq_true_eq] using he
    · intro i j
      rw [exact_entry]
      exact approximation_error _ _ _

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.numericQuery
#print axioms ExplicitRIP.Statement.numeric_answer
