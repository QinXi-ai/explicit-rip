import SignListModulated

/-! # Two rows of a real flat complex orthonormal basis -/

open Finset
open scoped Matrix ComplexConjugate Classical

namespace ExplicitRIP.Kernel
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (u : ι → EuclideanSpace ℂ ι) (r t : ι)

def pairCoeff (l : ι) : ℂ := conj (u l r) + conj (u l t)

theorem row_orth (ho : Orthonormal ℂ u) (p q : ι) :
    ∑ l, u l p * conj (u l q) = if p = q then 1 else 0 := by
  let A : Matrix ι ι ℂ := Matrix.of (fun p l ↦ u l p)
  have h : Aᴴ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have he := orthonormal_iff_ite.mp ho i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct] at he
    exact (sum_congr rfl fun _ _ ↦ mul_comm _ _).trans he
  have he := congrArg (fun B : Matrix ι ι ℂ ↦ B p q) (mul_eq_one_comm.mp h)
  rw [Matrix.mul_apply,Matrix.one_apply] at he
  exact he

lemma pair_synth (ho : Orthonormal ℂ u) (p : ι) :
    ∑ l, u l p * pairCoeff u r t l =
      (if p = r then 1 else 0) + (if p = t then 1 else 0) := by
  simp only [pairCoeff,mul_add,sum_add_distrib,row_orth u ho]

private lemma signs {b : ℝ} (hb : 0 < b) {x y : ℂ}
    (hx : x = b ∨ x = -(b:ℂ)) (hy : y = b ∨ y = -(b:ℂ)) :
    (if conj x + conj y ≠ 0 then (1:ℂ) else 0) * (2*(b:ℂ)^2) =
      x * conj y + (b:ℂ)^2 := by
  have hp : (b:ℂ) + b ≠ 0 := by rw [← two_mul]; positivity
  have hn : -(b:ℂ) + -b ≠ 0 := by rw [← neg_add,neg_ne_zero]; exact hp
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp only [map_neg,Complex.conj_ofReal,neg_add_cancel,add_neg_cancel,ne_eq,
      hp,hn,not_false_eq_true,not_true_eq_false,ite_true,ite_false] <;> ring

/-- With two distinct rows, precisely half the coefficients survive. -/
theorem pair_half (hrt : r ≠ t) (ho : Orthonormal ℂ u) {b : ℝ} (hb : 0 < b)
    (hf : ∀ l i, u l i = b ∨ u l i = -(b:ℂ)) :
    2 * (univ.filter (fun l ↦ pairCoeff u r t l ≠ 0)).card = Fintype.card ι := by
  have h := sum_congr (s₁:=univ) rfl (fun l _ ↦ signs hb (hf l r) (hf l t))
  rw [← sum_mul,sum_boole,sum_add_distrib,row_orth u ho,ite_eq_right hrt,zero_add,
    sum_const,card_univ,nsmul_eq_mul] at h
  have he : (2:ℂ) * (univ.filter (fun l ↦ pairCoeff u r t l ≠ 0)).card =
      Fintype.card ι := by
    apply mul_right_cancel₀ (show (b:ℂ)^2 ≠ 0 by positivity)
    rw [mul_comm (2:ℂ),mul_assoc]
    exact h
  exact_mod_cast he

end
end ExplicitRIP.Kernel

#print axioms ExplicitRIP.Kernel.row_orth
#print axioms ExplicitRIP.Kernel.pair_synth
#print axioms ExplicitRIP.Kernel.pair_half
