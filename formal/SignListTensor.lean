import SignListOrthogonal

/-!
# Flat tensor bases

The base two-by-two transform produces a real Walsh matrix at every
power of two. A different signed copy may be used in a single tensor
factor without altering flatness or orthogonality.
-/

open Finset Real

namespace ExplicitRIP.SignList
noncomputable section

variable {X B I : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]

def tensor (U : B → X → X → ℝ) (p q : B → X) := ∏ b, U b (p b) (q b)

theorem tensor_flat {U : B → X → X → ℝ} (hU : ∀ b, FlatOrthogonal (U b)) :
    FlatOrthogonal (tensor U) := by
  constructor
  · intro p q
    rw [Fintype.card_fun, Nat.cast_pow, tensor, ← prod_pow]
    rw [← card_univ (α := B), ← prod_const, ← prod_mul_distrib]
    exact Fintype.prod_eq_one _ (fun b ↦ (hU b).flat _ _)
  · intro p q
    simp only [tensor, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun b x ↦ U b x (p b) * U b x (q b))]
    simp only [fun b ↦ (hU b).orth]
    by_cases he : p = q
    · simp [he]
    · rw [ite_eq_right he]
      obtain ⟨b,hb⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ b) (ite_eq_right hb)

/-- Tensor basis using the signed copy in the distinguished factor. -/
def factors (W : X → X → ℝ) (σ : I × X → Bool) (a : B × I) (b : B) :=
  if b = a.1 then signed W σ a.2 else W

theorem FlatOrthogonal.tensor_basis {W : X → X → ℝ} (hW : FlatOrthogonal W)
    (σ : I × X → Bool) (a : B × I) : FlatOrthogonal (tensor (factors W σ a)) := by
  refine tensor_flat fun b ↦ ?_
  unfold factors
  split
  · exact hW.signed σ a.2
  · exact hW

/-- The normalized two-by-two Walsh transform. -/
def hadamard (x y : Bool) : ℝ := (if x && y then -1 else 1) / √2

theorem hadamard_flat : FlatOrthogonal hadamard := by
  have h : (√(2 : ℝ))^2 = 2 := sq_sqrt (by norm_num)
  constructor
  · intro x y
    cases x <;> cases y <;> norm_num [hadamard,div_pow,h]
  · intro y z
    simp only [Fintype.sum_bool, hadamard, div_mul_div_comm, ← sq, h]
    cases y <;> cases z <;> norm_num

theorem FlatOrthogonal.reindex {Y : Type} [Fintype Y] [DecidableEq Y]
    {W : Y → Y → ℝ} (hW : FlatOrthogonal W) (e : X ≃ Y) :
    FlatOrthogonal (fun x y ↦ W (e x) (e y)) := by
  constructor
  · intro x y
    rw [Fintype.card_congr e]
    exact hW.flat _ _
  · intro y z
    rw [e.sum_comp (fun i ↦ W i (e y) * W i (e z)), hW.orth]
    simp

/-- An explicit flat Walsh matrix after fixing a binary labeling. -/
def walsh {n : ℕ} (e : X ≃ (Fin n → Bool)) (x y : X) :=
  tensor (fun _ ↦ hadamard) (e x) (e y)

theorem walsh_flat {n : ℕ} (e : X ≃ (Fin n → Bool)) : FlatOrthogonal (walsh e) :=
  (tensor_flat (fun _ : Fin n ↦ hadamard_flat)).reindex e

theorem exists_walsh {n : ℕ} (h : Fintype.card X = 2^n) :
    ∃ W : X → X → ℝ, FlatOrthogonal W := by
  let e : X ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, h])
  exact ⟨walsh e,walsh_flat e⟩

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.tensor_basis
#print axioms ExplicitRIP.SignList.exists_walsh

