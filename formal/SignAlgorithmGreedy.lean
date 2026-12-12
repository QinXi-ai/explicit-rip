import SignAlgorithmConditional

/-! # Conditional-expectation search in a prescribed order -/

open Finset ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {N I R : Type} [DecidableEq N] [DecidableEq I] [DecidableEq R]

def choose (c : Partial N I R → ℕ) : List (N × I × R) → Partial N I R → Seeds N I R
  | [], b => fill b (fun _ _ ↦ false)
  | a :: l, b =>
    let u := lock b a false
    let v := lock b a true
    choose c l (if c u ≤ c v then u else v)

variable [Fintype I] [Fintype N] [Fintype R]
  {c : Partial N I R → ℕ} {F : Seeds N I R → ℕ}

theorem Correct.choose_zero (hc : Correct c F) (l : List (N × I × R)) (b : Partial N I R)
    (hl : ∀ a : N × I × R, a ∈ l ↔ b a.1 a.2 = none) (hd : l.Nodup)
    (h : c b < Fintype.card (Seeds N I R)) : F (choose c l b) = 0 := by
  induction l generalizing b with
  | nil =>
    have he (x : Seeds N I R) : fill b x = choose c [] b := by
      funext n i
      have ht : b n i ≠ none := mt (hl (n,i)).mpr (List.not_mem_nil)
      simp only [choose,fill]
      cases hv : b n i with
      | none => exact (ht hv).elim
      | some => rfl
    rw [hc] at h
    simp only [he,sum_const,card_univ,smul_eq_mul] at h
    by_contra hn
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn))) h
  | cons a l ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp hd
    have he := hc.split b a ((hl a).mp (List.mem_cons_self))
    have hi (v : Bool) (hv : c (lock b a v) ≤ c b) : F (choose c l (lock b a v)) = 0 := by
      refine ih _ ?_ hd (hv.trans_lt h)
      intro p
      by_cases hp : p = a
      · simp [hp,ha,lock]
      · simpa [hp,lock] using hl p
    rw [choose]
    dsimp only
    split <;> exact hi _ (by omega)

end ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.SignAlgorithm

open Finset ExplicitRIP.SignTest

variable {N I R : Type} [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R]

def search (c : Partial N I R → ℕ) : Seeds N I R :=
  choose c (indices N ×ˢ (indices I ×ˢ indices R)) (fun _ _ ↦ none)

theorem search_zero {c : Partial N I R → ℕ} {F : Seeds N I R → ℕ}
    (hc : Correct c F) (h : avg (fun x ↦ (F x : ℝ)) < 1) :
    F (search c) = 0 := by
  refine hc.choose_zero _ _ ?_ ((ordered_nodup N).product
    ((ordered_nodup I).product (ordered_nodup R))) ?_
  · rintro ⟨n,i,r⟩
    simp [List.mem_product]
  · have hp : 0 < (Fintype.card (Seeds N I R) : ℝ) := by positivity
    rw [avg,div_lt_iff₀ hp,one_mul] at h
    rw [hc]
    change ∑ x, F x < Fintype.card (Seeds N I R)
    exact_mod_cast h

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.Correct.choose_zero
#print axioms ExplicitRIP.SignAlgorithm.search_zero
