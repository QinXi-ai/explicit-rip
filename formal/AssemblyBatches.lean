import AssemblyProjection

/-! # Summation across batches and restoration of discarded inputs -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {e : W → ℝ}
variable {A B R : Type*} [Fintype B] [Fintype R]

def inBatch (D : Finset A) (batch : A → B) (b : B) (R : Type*) [Fintype R] :=
  (D.filter fun a ↦ batch a = b) ×ˢ (univ : Finset R)

omit [Fintype B] in
lemma mem_batch (D : Finset A) (batch : A → B) (b : B) (i : A × R) :
    i ∈ inBatch D batch b R ↔ i.1 ∈ D ∧ batch i.1 = b := by
  simp [inBatch]

lemma sum_batches (D : Finset A) (batch : A → B) (f : A → R → ℝ) :
    (∑ b, ∑ i ∈ inBatch D batch b R, f i.1 i.2) = ∑ a ∈ D, ∑ s, f a s := by
  simp only [inBatch, sum_product]
  exact sum_fiberwise D batch (fun a ↦ ∑ s, f a s)

def Compress (D : Finset A) (batch : A → B) (P : A → R → W →ₗ[ℂ] W) (e : W → ℝ)
    (C : ℝ) : Prop :=
  ∀ b, ∀ J ⊆ inBatch D batch b R, ∀ w,
    ∑ i ∈ J, e (P i.1 i.2 w) ≤ C * (1 + (J.card:ℝ) / Fintype.card R) * e w

theorem batches (he : e 0 = 0) {D : Finset A} {batch : A → B}
    {P F : A → R → W →ₗ[ℂ] W} {C : ℝ} (hc : Compress D batch P e C)
    (hp : ∀ a ∈ D, ∀ s, Projector e (F a s))
    (hF : ∀ a ∈ D, ∀ a' ∈ D, batch a = batch a' → ∀ s s',
      Function.Commute (F a s) (F a' s'))
    (hP : ∀ a ∈ D, ∀ a' ∈ D, ∀ s s', Function.Commute (F a s) (P a' s'))
    (w : W) :
    (∑ a ∈ D, ∑ s, e (P a s (F a s w))) ≤
      C * (Fintype.card B * e w + (∑ a ∈ D, ∑ s, e (F a s w)) / Fintype.card R) := by
  have H (b : B) :
      (∑ i ∈ inBatch D batch b R, e (P i.1 i.2 (F i.1 i.2 w))) ≤
        C * (e w + (∑ i ∈ inBatch D batch b R, e (F i.1 i.2 w)) / Fintype.card R) := by
    have hj := mem_batch (R:=R) D batch b
    exact batch_bound (F:=fun i : A × R ↦ F i.1 i.2) he (fun i ↦ P i.1 i.2)
      (fun i hi ↦ hp _ ((hj i).mp hi).1 _)
      (fun i hi j hj' ↦ hF _ ((hj i).mp hi).1 _ ((hj j).mp hj').1
        (((hj i).mp hi).2.trans ((hj j).mp hj').2.symm) _ _)
      (fun i hi j hj' ↦ hP _ ((hj i).mp hi).1 _ ((hj j).mp hj').1 _ _)
      (hc b) w
  have ht := sum_le_sum (s:=univ) (fun b _ ↦ H b)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div,
    sum_batches D batch (fun a s ↦ e (F a s w)),
    sum_batches D batch (fun a s ↦ e (P a s (F a s w)))] at ht
  exact ht

omit [Fintype B] in
theorem restore {D : Finset A} {P F : A → R → W →ₗ[ℂ] W}
    (he : ∀ w, 0 ≤ e w) (hsub : ∀ v w, e (v-w) ≤ 2 * e v + 2 * e w)
    (hp : ∀ a ∈ D, ∀ s, Projector e (F a s))
    (hP : ∀ a ∈ D, ∀ s, Function.Commute (F a s) (P a s))
    (hpart : ∀ a ∈ D, ∀ v, ∑ s, e (P a s v) ≤ e v)
    (w : W) (Z : A → W) :
    (∑ a ∈ D, ∑ s, e (P a s (F a s (Z a)))) ≤
      2 * (∑ a ∈ D, ∑ s, e (P a s (F a s w))) + 2 * ∑ a ∈ D, e (w-Z a) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a ha ↦ ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hpart a ha (w-Z a)) (by norm_num : (0:ℝ) ≤ 2)))
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun s _ ↦ ?_
  have h := hsub (P a s (F a s w)) (P a s (F a s (w-Z a)))
  have h₁ : P a s (F a s w) - P a s (F a s (w-Z a)) = P a s (F a s (Z a)) := by
    rw [← map_sub, ← map_sub, sub_sub_cancel]
  rw [h₁, ← hP a ha s (w-Z a)] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hp a ha s).contract he _)
    (by norm_num)))

omit [Fintype B] in
theorem restore_hits [Nonempty R] {D : Finset A} {F : A → R → W →ₗ[ℂ] W}
    (he : ∀ w, 0 ≤ e w) (hsub : ∀ v w, e (v-w) ≤ 2 * e v + 2 * e w)
    (hp : ∀ a ∈ D, ∀ s, Projector e (F a s))
    (hneg : ∀ v, e (-v) = e v)
    (w : W) (Z : A → W) {μ : ℝ} (hμ : 0 ≤ μ)
    (hZ : ∀ a ∈ D, e (Z a) ≤ e w)
    (hh : ∀ a ∈ D, ∑ s, e (F a s (Z a)) ≤ μ * Fintype.card R * e (Z a)) :
    (∑ a ∈ D, ∑ s, e (F a s w)) / Fintype.card R ≤
      2 * D.card * μ * e w + 2 * ∑ a ∈ D, e (w-Z a) := by
  have hr : (0:ℝ) < Fintype.card R := by positivity
  have hdir (a) (ha : a ∈ D) :
      (∑ s, e (F a s w)) / Fintype.card R ≤ 2 * μ * e w + 2 * e (w-Z a) := by
    apply (div_le_iff₀ hr).mpr
    have hstep (s : R) :
        e (F a s w) ≤ 2 * e (F a s (Z a)) + 2 * e (w-Z a) := by
      have h := hsub (F a s (Z a)) (F a s (Z a-w))
      rw [← map_sub, sub_sub_cancel] at h
      have hsym : e (Z a-w) ≤ e (w-Z a) := by
        exact le_of_eq (by rw [← neg_sub w (Z a), hneg])
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (((hp a ha s).contract he _).trans hsym) (by norm_num)))
    refine (sum_le_sum (s:=univ) (fun s _ ↦ hstep s)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have h := (hh a ha).trans (mul_le_mul_of_nonneg_left (hZ a ha) (mul_nonneg hμ hr.le))
    linarith
  rw [sum_div]
  refine (sum_le_sum hdir).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.batches
#print axioms ExplicitRIP.Assembly.restore
#print axioms ExplicitRIP.Assembly.restore_hits
