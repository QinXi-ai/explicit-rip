import SignAlgorithmBits
import SignAlgorithmTop
import SignListTensor

/-! # Integer square scores for all signed supports of the Walsh factor -/

open Finset Real ExplicitRIP.SignTest ExplicitRIP.SignList

namespace ExplicitRIP.SignAlgorithm

variable {X I : Type} {n : ℕ}

/-- The real normalization is recovered only in the correctness proof. -/
def walshInt (e : X ≃ (Fin n → Bool)) (x y : X) : ℤ :=
  ∏ i, if (e x i && e y i) then -1 else 1

def listScore (W : X → X → ℤ) (σ : I × X → Bool) (S : Finset X)
    (s : X → Bool) (q : I × X) : ℤ :=
  ∑ x ∈ S, sgn (s x) * (sgn (σ (q.1,x)) * W x q.2)

def squareScore (W : X → X → ℤ) (σ : I × X → Bool) (S : Finset X)
    (s : X → Bool) (q : I × X) : ℕ := (listScore W σ S s q).natAbs ^ 2

variable (e : X ≃ (Fin n → Bool)) (σ : I × X → Bool) (S : Finset X)
variable (s : X → Bool) (q : I × X)

lemma walshInt_abs (x y : X) : |(walshInt e x y : ℝ)| = 1 := by
  simp only [walshInt, Int.cast_prod, abs_prod]
  exact prod_eq_one fun i _ ↦ by split <;> norm_num

lemma squareScore_le :
    squareScore (walshInt e) σ S s q ≤ S.card^2 := by
  have h : |(listScore (walshInt e) σ S s q : ℝ)| ≤ S.card := by
    rw [listScore,Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [Int.cast_mul,abs_mul,walshInt_abs]
    have hb (b : Bool) : |(sgn b : ℝ)| = 1 := by cases b <;> norm_num [sgn]
    simp [hb]
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [show |(listScore (walshInt e) σ S s q : ℝ)| =
      ((listScore (walshInt e) σ S s q).natAbs : ℝ) by simp] at he
  exact_mod_cast he

variable [Fintype X]

lemma walshInt_normalized (x y : X) :
    walsh e x y = (walshInt e x y : ℝ) / √(Fintype.card X : ℝ) := by
  have hx : Fintype.card X = 2^n := by
    rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have hs : √(Fintype.card X : ℝ) = (√(2:ℝ))^n := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (Nat.cast_nonneg _), hx, ← pow_mul, mul_comm n, pow_mul,
      sq_sqrt (by norm_num)]
    push_cast
    rfl
  simp only [walsh,tensor,hadamard,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,
    walshInt,Int.cast_prod,hs]
  congr 1
  exact prod_congr rfl fun i _ ↦ by split <;> norm_num

lemma squareScore_cast :
    (squareScore (walshInt e) σ S s q : ℝ) = Fintype.card X *
      (∑ x ∈ S, sign (s x) * entry (walsh e) σ x q)^2 := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := by
    have : Nonempty X := ⟨q.2⟩
    exact_mod_cast Fintype.card_ne_zero
  simp only [squareScore,Nat.cast_pow,Nat.cast_natAbs,Int.cast_abs,sq_abs,
    entry,walshInt_normalized,← mul_div_assoc,← sum_div,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  rw [mul_div_assoc,mul_div_cancel₀ _ hx]
  simp only [listScore,Int.cast_sum,Int.cast_mul,sgn_cast]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.squareScore_le
#print axioms ExplicitRIP.SignAlgorithm.squareScore_cast

