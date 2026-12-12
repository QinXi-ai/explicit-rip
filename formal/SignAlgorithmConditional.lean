import SignAlgorithmLinear

/-!
# Choosing each bit by its two exact conditional counts

Previously fixed bits can still be sampled as dummy bits. They appear
twice with identical scores. The common denominator is thus the original
number of completions throughout the whole recursion.
-/

open Finset

namespace ExplicitRIP.SignAlgorithm

variable {N I R : Type} [DecidableEq N] [DecidableEq I] [DecidableEq R]
  (b : Partial N I R) (a : N × I × R)

def lock (v : Bool) : Partial N I R := fun n i ↦ if (n,i) = a then some v else b n i

def toggle : Seeds N I R ≃ Seeds N I R where
  toFun x n i := if (n,i) = a then !(x n i) else x n i
  invFun x n i := if (n,i) = a then !(x n i) else x n i
  left_inv x := by funext n i; by_cases h : (n,i) = a <;> simp [h]
  right_inv x := by funext n i; by_cases h : (n,i) = a <;> simp [h]

lemma fill_lock (h : b a.1 a.2 = none) (x : Seeds N I R) :
    fill (lock b a (x a.1 a.2)) x = fill b x := by
  funext n i
  by_cases he : (n,i) = a
  · subst a
    simp [fill,lock,h]
  · simp [fill,lock,he]

lemma fill_toggle (h : b a.1 a.2 = none) (x : Seeds N I R) :
    fill (lock b a (!(x a.1 a.2))) x = fill b (toggle a x) := by
  funext n i
  by_cases he : (n,i) = a
  · subst a
    simp [fill,lock,toggle,h]
  · simp [fill,lock,toggle,he]

variable [Fintype I] [Fintype N] [Fintype R]

def Correct (c : Partial N I R → ℕ) (F : Seeds N I R → ℕ) :=
  ∀ p, c p = ∑ x : Seeds N I R, F (fill p x)

variable {c : Partial N I R → ℕ} {F : Seeds N I R → ℕ}

lemma Correct.split (hc : Correct c F) (h : b a.1 a.2 = none) :
    c (lock b a false) + c (lock b a true) = c b + c b := by
  rw [hc,hc,hc,← sum_add_distrib]
  conv_rhs => rhs; rw [← Equiv.sum_comp (toggle a)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← fill_lock b a h x,← fill_toggle b a h x]
  cases x a.1 a.2
  · rfl
  · exact add_comm _ _

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.Correct.split
