import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Finite averages and the uniform sign cube -/

open Finset

namespace ExplicitRIP.SignTest
noncomputable section

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]

def sign (b : Bool) : ℝ := if b then 1 else -1

def avg (f : α → ℝ) : ℝ := (∑ a, f a) / (Fintype.card α : ℝ)

def score (x : ι → ℝ) (σ : ι → Bool) : ℝ := ∑ i, sign (σ i) * x i

lemma avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ ↦ h a) (Nat.cast_nonneg _)

lemma avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α ↦ c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

lemma avg_add (f g : α → ℝ) : avg (fun a ↦ f a + g a) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]; rfl

lemma avg_sub (f g : α → ℝ) : avg (fun a ↦ f a - g a) = avg f - avg g := by
  rw [avg, sum_sub_distrib, sub_div]; rfl

lemma avg_mul (c : ℝ) (f : α → ℝ) : avg (fun a ↦ c * f a) = c * avg f := by
  rw [avg, ← mul_sum, mul_div_assoc]; rfl

lemma avg_equiv (e : α ≃ β) (f : β → ℝ) : avg (fun a ↦ f (e a)) = avg f := by
  rw [avg, avg, Equiv.sum_comp e f, Fintype.card_congr e]

omit [Fintype β] in
lemma avg_sum (A : Finset β) (f : β → α → ℝ) :
    avg (fun a ↦ ∑ b ∈ A, f b a) = ∑ b ∈ A, avg (f b) := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

lemma avg_prod [DecidableEq ι] (f : ι → α → ℝ) :
    avg (fun a : ι → α ↦ ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [← Fintype.prod_sum f, Fintype.card_fun, Nat.cast_pow, prod_div_distrib, prod_const,
    card_univ]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.avg_prod
