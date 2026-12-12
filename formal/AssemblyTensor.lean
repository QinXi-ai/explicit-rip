import AssemblyPair

/-! # Rectangular restrictions with all frame coordinates retained -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section


variable {α β κ : Type} [Fintype κ]

def gram (G : κ → κ → ℂ) (u v : κ → ℂ) : ℂ :=
  ∑ j, conj (u j) * ∑ k, G j k * v k

def GramBound (G : κ → κ → ℂ) : Prop :=
  ∀ v : κ → ℂ, ∑ j, ‖∑ k, G j k * v k‖^2 ≤ 16 * ∑ k, ‖v k‖^2

def RectBound (M : α → β → ℂ) (A : Finset α) (B : Finset β) (d : ℝ) : Prop :=
  ∀ v : α → ℂ, ∑ y ∈ B, ‖∑ x ∈ A, M x y * v x‖^2 ≤ d^2 * ∑ x ∈ A, ‖v x‖^2

def tensorForm (M : α → β → ℂ) (A : Finset α) (B : Finset β)
    (G : κ → κ → ℂ) (f : α → κ → ℂ) (g : β → κ → ℂ) : ℂ :=
  ∑ x ∈ A, ∑ y ∈ B, M x y * gram G (f x) (g y)

lemma tensor_swap (M : α → β → ℂ) (A : Finset α) (B : Finset β)
    (G : κ → κ → ℂ) (f : α → κ → ℂ) (g : β → κ → ℂ) :
    tensorForm M A B G f g =
      ∑ y ∈ B, ∑ j, (∑ x ∈ A, M x y * conj (f x j)) * ∑ k, G j k * g y k := by
  rw [tensorForm, sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [gram, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

theorem tensor_bound {M : α → β → ℂ} {A : Finset α} {B : Finset β} {d : ℝ}
    (hd : 0 ≤ d) (hm : RectBound M A B d) {G : κ → κ → ℂ} (hG : GramBound G)
    (f : α → κ → ℂ) (g : β → κ → ℂ) :
    ‖tensorForm M A B G f g‖ ≤
      (4*d) * Real.sqrt (∑ x ∈ A, en (f x)) * Real.sqrt (∑ y ∈ B, en (g y)) := by
  let u (y : β) (j : κ) := ∑ x ∈ A, M x y * conj (f x j)
  let v (y : β) (j : κ) := ∑ k, G j k * g y k
  have h₁ : ∑ y ∈ B, en (u y) ≤ d^2 * ∑ x ∈ A, en (f x) := by
    unfold en
    rw [sum_comm, sum_comm (s:=A), mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    simpa only [Complex.norm_conj] using hm (fun x ↦ conj (f x j))
  have h₂ : ∑ y ∈ B, en (v y) ≤ 16 * ∑ y ∈ B, en (g y) := by
    rw [mul_sum]
    exact sum_le_sum fun y _ ↦ hG (g y)
  have ha : 0 ≤ ∑ x ∈ A, en (f x) := sum_nonneg fun _ _ ↦ en_nonneg _
  have hb : 0 ≤ ∑ y ∈ B, en (g y) := sum_nonneg fun _ _ ↦ en_nonneg _
  rw [tensor_swap]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  refine (pair_sq (fun y _ ↦ en_nonneg (u y)) (fun y _ ↦ en_nonneg (v y))
    (fun y _ ↦ Walsh.cauchy univ (u y) (v y))).trans ?_
  refine (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ ↦ en_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  ring

/-- Transport a restricted matrix estimate through arbitrary bijections
of its two index sets. The two sets can have different sizes. -/
theorem rect_of_equiv {M : α → β → ℂ} {A : Finset α} {B : Finset β}
    {X Y : Type} [Fintype X] [Fintype Y] (p : A ≃ X) (r : B ≃ Y)
    (H : EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ Y)
    (hH : ∀ u y, H u (r y) = ∑ x : A, M x.val y.val * u (p x))
    {d : ℝ} (hn : ‖H‖ ≤ d) : RectBound M A B d := by
  intro v
  let u : EuclideanSpace ℂ X := WithLp.toLp 2 (fun x ↦ v (p.symm x).val)
  have hu (x : A) : u (p x) = v x.val := by simp [u]
  have h := (H.le_opNorm u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← r.sum_comp (fun y ↦ ‖H u y‖^2), ← p.sum_comp (fun x ↦ ‖u x‖^2)] at hsq
  simp only [hH, hu] at hsq
  rw [← sum_attach B, ← sum_attach A]
  simp only [attach_eq_univ]
  simpa only [← Finset.sum_attach A, attach_eq_univ] using hsq

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.tensor_bound
#print axioms ExplicitRIP.Assembly.rect_of_equiv
