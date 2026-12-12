import RipAlgorithmField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counts for binary arithmetic and the ordered reduction-word search -/

open ExplicitRIP.RipSize.Algorithm.Binary

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {A : Type}

/-- Instrumented first-success search. A unit counts one call of p. -/
def scan (p : A → Bool) : List A → Option A × ℕ
  | [] => (none,0)
  | x::l =>
    if p x then (some x,1) else
      let r := scan p l
      (r.1, r.2 + 1)

theorem scan_spec (p : A → Bool) (l : List A) :
    (scan p l).1 = l.find? p ∧ (scan p l).2 ≤ l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x l ih =>
    by_cases h : p x = true
    · simp [scan,h]
    · simp only [scan,h,List.find?_cons,List.length_cons]
      exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

variable {n : ℕ}

theorem reduction_scan (hn : 0 < n) :
    let r := scan (fun x ↦ decide (Valid hn x)) (trials n)
    r.1.getD 0 = reduction hn ∧ r.2 ≤ 2^n := by
  obtain ⟨he,hc⟩ := scan_spec (fun x ↦ decide (Valid hn x)) (trials n)
  exact ⟨congrArg (fun y ↦ y.getD 0) he,hc.trans_eq (trials_size n)⟩

/-- One case for each quantified law in Valid, in the same order. -/
abbrev Laws (A : Type) := (A × A × A) ⊕ (A × A) ⊕ A ⊕ (A × A × A) ⊕ A ⊕ (A × A)

def law (hn : 0 < n) (r : Word n) : Laws (Word n) → Prop
  | .inl (a,b,c) => prod r (prod r a b) c = prod r a (prod r b c)
  | .inr (.inl (a,b)) => prod r a b = prod r b a
  | .inr (.inr (.inl a)) => prod r (unit hn) a = a
  | .inr (.inr (.inr (.inl (a,b,c)))) => prod r a (b+c) = prod r a b + prod r a c
  | .inr (.inr (.inr (.inr (.inl a)))) => prod r 0 a = 0
  | .inr (.inr (.inr (.inr (.inr (a,b))))) => prod r a b = 0 → a = 0 ∨ b = 0

theorem valid_iff_laws (hn : 0 < n) (r : Word n) :
    Valid hn r ↔ ∀ t, law hn r t := by
  simp only [Valid,Sum.forall,Prod.forall,law]

theorem law_count (A : Type) [Fintype A] :
    Fintype.card (Laws A) =
      2*(Fintype.card A)^3 + 2*(Fintype.card A)^2 + 2*Fintype.card A := by
  simp only [Laws,Fintype.card_sum,Fintype.card_prod]
  ring

/-- All candidate-law pairs, including those skipped after an early success. -/
theorem field_cases (n : ℕ) :
    (trials n).length * Fintype.card (Laws (Word n)) ≤ 6*(2^n)^4 := by
  have h : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
  have h₂ := Nat.pow_le_pow_right h (by decide : 2 ≤ 3)
  have h₁ : 2^n ≤ (2^n)^3 := by simpa using Nat.pow_le_pow_right h (by decide : 1 ≤ 3)
  have hw : Fintype.card (Word n) = 2^n := (Fintype.card_congr (index n)).trans (Fintype.card_fin _)
  rw [trials_size,law_count,hw]
  refine (Nat.mul_le_mul_left _ (show 2*(2^n)^3 + 2*(2^n)^2 + 2*2^n ≤ 6*(2^n)^3 by
    linarith only [h₁,h₂])).trans_eq ?_
  ring

/-- Multiplication forms n summands. Their shift counts total at most n². -/
theorem shift_count (n : ℕ) : ∑ i : Fin n, i.val ≤ n^2 := by
  refine (Finset.sum_le_sum fun i _ ↦ i.isLt.le).trans_eq ?_
  simp [sq]

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.scan_spec
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.reduction_scan
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.valid_iff_laws
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.field_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.shift_count
