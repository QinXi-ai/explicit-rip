import AssemblyBatches
import RestrictedDegree

/-! # The mixed input estimate with actual spatial multipliers -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section


variable {A B R : Type} [Fintype B] [Fintype R] [Nonempty R]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pointwise {ι : Type} (P : E →ₗ[ℂ] E) : (ι → E) →ₗ[ℂ] (ι → E) where
  toFun f x := P (f x)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [Fintype B] [Nonempty R] in
lemma lift_compress {ι : Type} [Fintype ι]
    {D : Finset A} {batch : A → B} {P : A → R → E →ₗ[ℂ] E}
    {C : ℝ} (hc : Compress D batch P (fun v ↦ ‖v‖^2) C) :
    Compress D batch (fun a s ↦ pointwise (ι:=ι) (P a s)) en C := by
  intro b I hI f
  unfold en
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun x _ ↦ hc b I hI (f x)

omit [Fintype B] [Nonempty R] in
lemma lift_resolution {ι : Type} [Fintype ι] (P : R → E →ₗ[ℂ] E)
    (hP : ∀ v, ∑ s, ‖P s v‖^2 ≤ ‖v‖^2) (f : ι → E) :
    ∑ s, en (pointwise (P s) f) ≤ en f := by
  unfold en
  rw [sum_comm]
  exact sum_le_sum fun x _ ↦ hP (f x)

/-- Total coefficient from the batch estimate and the two restoration costs.
Here r is the number of batches and d counts eligible target groups. -/
def mixedCost (C μ H : ℝ) (r d : ℕ) : ℝ :=
  2*C*(r + 2*d*μ + 2*H) + 2*H

set_option maxHeartbeats 800000 in
theorem all_targets {ι : Type} [Fintype ι] {D : Finset A} {batch : A → B}
    {F : A → R → (ι → E) →ₗ[ℂ] (ι → E)} {P : A → R → E →ₗ[ℂ] E}
    {C μ H : ℝ} (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    (hc : Compress D batch P (fun v ↦ ‖v‖^2) C)
    (hpart : ∀ a ∈ D, ∀ v, ∑ s, ‖P a s v‖^2 ≤ ‖v‖^2)
    (hp : ∀ a ∈ D, ∀ s, Projector en (F a s))
    (hF : ∀ a ∈ D, ∀ a' ∈ D, batch a = batch a' → ∀ s s',
      Function.Commute (F a s) (F a' s'))
    (hP : ∀ a ∈ D, ∀ a' ∈ D, ∀ s s',
      Function.Commute (F a s) (pointwise (P a' s')))
    (w : ι → E) (Z : A → ι → E)
    (hZ : ∀ a ∈ D, en (Z a) ≤ en w)
    (hex : ∑ a ∈ D, en (w-Z a) ≤ H * en w)
    (hh : ∀ a ∈ D, ∑ s, en (F a s (Z a)) ≤ μ * Fintype.card R * en (Z a)) :
    ∑ a ∈ D, ∑ s, en (pointwise (P a s) (F a s (Z a))) ≤
      mixedCost C μ H (Fintype.card B) D.card * en w := by
  have hneg (v : ι → E) : en (-v) = en v := by simp [en]
  have h₁ := restore (e:=@en ι E _ _) (F:=F) (P:=fun a s ↦ pointwise (P a s)) en_nonneg en_sub_le hp (fun a ha s ↦ hP a ha a ha s s)
    (fun a ha ↦ lift_resolution _ (hpart a ha)) w Z
  have h₂ := batches (F:=F) (P:=fun a s ↦ pointwise (P a s)) en_zero (lift_compress (ι:=ι) hc) hp hF hP w
  have h₃ := restore_hits (e:=@en ι E _ _) (F:=F) en_nonneg en_sub_le hp hneg w Z hμ hZ hh
  refine h₁.trans ((add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hex (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  have h₄ := h₃.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hex
    (by norm_num : (0:ℝ) ≤ 2)))
  unfold mixedCost
  linarith only [mul_le_mul_of_nonneg_left h₄ hC]

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.lift_compress
#print axioms ExplicitRIP.Assembly.all_targets
