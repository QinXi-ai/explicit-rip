import SignTestFrameBase

/-! # Extending the finite cross tests to products of real unit balls -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {I R N : Type} [Fintype R] [Fintype N]

/-- A net inside the real unit ball, with covering radius 1/8. -/
structure BlockNet (A : Finset (R → ℝ)) : Prop where
  unit : ∀ {x}, x ∈ A → ∑ k, (x k)^2 ≤ 1
  cover : ∀ {x : R → ℝ}, (∑ k, (x k)^2) ≤ 1 →
    ∃ y ∈ A, ∑ k, (x k-y k)^2 ≤ (1/8 : ℝ)^2

def BlockBall (u : I → R → ℝ) : Prop := ∀ i, ∑ k, (u i k)^2 ≤ 1

private def error8 (u v : I → R → ℝ) := fun i k ↦ 8 * (u i k - v i k)

private lemma BlockNet.approximate {A : Finset (R → ℝ)} (ha : BlockNet A)
    {u : I → R → ℝ} (hu : BlockBall u) :
    ∃ u' : I → R → ℝ, (∀ i, u' i ∈ A) ∧ BlockBall u' ∧ BlockBall (error8 u u') := by
  choose u' hmem he using fun i ↦ ha.cover (hu i)
  refine ⟨u', hmem, fun i ↦ ha.unit (hmem i), fun i ↦ ?_⟩
  simp only [error8, mul_pow, ← mul_sum]
  linarith only [he i]

omit [Fintype N] in
private lemma block_bound (Z : N → I × R → ℝ) {u : I → R → ℝ} (hu : BlockBall u)
    (i : I) (n : N) : |block Z i (u i) n| ≤ ∑ k, |Z n (i,k)| := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun k _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).mp
    ((single_le_sum (f := fun k ↦ (u i k)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ k)).trans (hu i)))

private lemma cross_bdd (Z Y : N → I × R → ℝ) (M : Finset (I × I)) :
    BddAbove {z | ∃ u v, BlockBall u ∧ BlockBall v ∧ z = |cross Z Y M u v|} := by
  refine ⟨∑ e ∈ M, ∑ n, (∑ k, |Z n (e.1,k)|) * (∑ k, |Y n (e.2,k)|), ?_⟩
  rintro z ⟨u, v, hu, hv, rfl⟩
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ ↦ ?_))
  rw [abs_mul]
  exact mul_le_mul (block_bound Z hu e.1 n) (block_bound Y hv e.2 n)
    (abs_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)

omit [Fintype N] in
private lemma block_error8 (Z : N → I × R → ℝ) (u u' : I → R → ℝ) (i : I) (n : N) :
    block Z i (error8 u u' i) n = 8 * (block Z i (u i) n - block Z i (u' i) n) := by
  rw [block, block, block, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ ↦ by unfold error8; ring

private lemma cross_error8 (Z Y : N → I × R → ℝ) (M : Finset (I × I))
    (u u' v v' : I → R → ℝ) :
    8 * (cross Z Y M u v - cross Z Y M u' v') =
      cross Z Y M (error8 u u') v + cross Z Y M u' (error8 v v') := by
  simp only [cross, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, block_error8]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Replace one side at a time. Both errors together cost at most one
quarter of the supremum over the original products of balls. -/
theorem CrossTests.unit {A : Finset (R → ℝ)} {ℓ : ℝ} {Z Y : N → I × R → ℝ}
    (h : CrossTests A ℓ Z Y) (ha : BlockNet A) (P S : Finset I) (M : Finset (I × I))
    (hM : M ⊆ P ×ˢ S) {u v : I → R → ℝ} (hu : BlockBall u) (hv : BlockBall v) :
    |cross Z Y M u v| ≤ (4/3:ℝ) * 256 * √((M.card:ℝ) / Fintype.card N *
      (((P.card:ℝ) + S.card) * Fintype.card R + M.card * ℓ)) := by
  let E := {z | ∃ u v, BlockBall u ∧ BlockBall v ∧ z = |cross Z Y M u v|}
  let b := 256 * √((M.card:ℝ) / Fintype.card N *
      (((P.card:ℝ) + S.card) * Fintype.card R + M.card * ℓ))
  have hs {f g : I → R → ℝ} (hf : BlockBall f) (hg : BlockBall g) :
      |cross Z Y M f g| ≤ sSup E := le_csSup (cross_bdd Z Y M) ⟨f,g,hf,hg,rfl⟩
  have hle : sSup E ≤ b + sSup E / 4 := by
    refine csSup_le (s := E) ⟨|cross Z Y M u v|, u, v, hu, hv, rfl⟩ ?_
    rintro _ ⟨f,g,hf,hg,rfl⟩
    obtain ⟨f',hf',hf₁,hf₂⟩ := ha.approximate hf
    obtain ⟨g',hg',hg₁,hg₂⟩ := ha.approximate hg
    have hb : |cross Z Y M f' g'| ≤ b :=
      h P S M hM f' g' (fun i _ ↦ hf' i) (fun j _ ↦ hg' j)
    have he : |8 * (cross Z Y M f g - cross Z Y M f' g')| ≤ sSup E + sSup E := by
      rw [cross_error8]
      exact (abs_add_le _ _).trans (add_le_add (hs hf₂ hg) (hs hf₁ hg₂))
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at he
    have hab := abs_add_le (cross Z Y M f' g') (cross Z Y M f g - cross Z Y M f' g')
    rw [add_sub_cancel] at hab
    linarith only [hab, he, hb]
  apply (hs hu hv).trans
  unfold b at hle
  linarith only [hle]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.CrossTests.unit
