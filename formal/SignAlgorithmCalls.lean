import SignAlgorithmFirst
import SignAlgorithmGreedy

/-! # Cost annotations for the two searches over signs -/

open Finset

namespace ExplicitRIP.SignAlgorithm

/-- The extra natural number counts objective evaluations. -/
def compared {A : Type} (score : A → ℚ) (init : A) : List A → A × ℕ
  | [] => (init,0)
  | x :: l =>
    let p := compared score init l
    (if score x ≤ score p.1 then x else p.1,p.2+2)

theorem compared_eq {A : Type} (score : A → ℚ) (init : A) (l : List A) :
    compared score init l = (minimize score init l,2*l.length) := by
  induction l with
  | nil => simp [compared,minimize]
  | cons x l ih => simp [compared,ih,minimize,Nat.mul_succ]

theorem first_sizes {I X : Type} [Fintype X] (W : X → X → ℤ) (σ : I × X → Bool)
    [Fintype I] (S : Finset X) (s : X → Bool) :
    topSum univ (squareScore W σ S s) (Fintype.card X) (S.card^2) ≤ (Fintype.card X)^3 ∧
      Fintype.card X * S.card ≤ (Fintype.card X)^2 := by
  have hh := card_le_univ S
  constructor
  · unfold topSum
    refine (sum_le_sum (fun _ _ ↦ min_le_left _ _)).trans ?_
    rw [sum_const,card_range,smul_eq_mul,pow_succ _ 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)
  · rw [sq]
    exact Nat.mul_le_mul_left _ hh

variable {N I R : Type} [DecidableEq N] [DecidableEq I] [DecidableEq R]

/-- The extra number counts full conditional histograms, two per sign. -/
def counted (c : Partial N I R → ℕ) : List (N × I × R) → Partial N I R → Seeds N I R × ℕ
  | [], b => (fill b (fun _ _ ↦ false),0)
  | a :: l, b =>
    let u := lock b a false
    let v := lock b a true
    let p := counted c l (if c u ≤ c v then u else v)
    (p.1,p.2+2)

theorem counted_eq (c : Partial N I R → ℕ) (l : List (N × I × R)) (b : Partial N I R) :
    counted c l b = (choose c l b,2*l.length) := by
  induction l generalizing b with
  | nil => simp [counted,choose]
  | cons x l ih => simp [counted,ih,choose,Nat.mul_succ]

end ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.SignAlgorithm

theorem counted_search {N I R : Type} [Fintype N] [Fintype I] [Fintype R]
    [LinearOrder N] [LinearOrder I] [LinearOrder R] (c : Partial N I R → ℕ) :
    counted c (indices N ×ˢ (indices I ×ˢ indices R)) (fun _ _ ↦ none) =
      (search c, 2*Fintype.card N*Fintype.card (I × R)) := by
  rw [counted_eq]
  simp [search,List.length_product,Fintype.card_prod,mul_assoc]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.compared_eq
#print axioms ExplicitRIP.SignAlgorithm.first_sizes
#print axioms ExplicitRIP.SignAlgorithm.counted_search
