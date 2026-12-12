import SignListFramePair
import FramePairFull

/-! # Class norms and cross Gram norms on arbitrary complex vectors -/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

section Dual
variable {Y J : Type} [Fintype Y] [Fintype J]

/-- A bound of two on the synthesis norm gives the same bound on
the adjoint, stated without selecting a basis of singular vectors. -/
lemma adjoint_energy (A : Y → J → ℂ)
    (h : ∀ x : J → ℂ, (∑ y, ‖∑ j, A y j * x j‖^2) ≤ 4 * ∑ j, ‖x j‖^2) (v : Y → ℂ) :
    (∑ j, ‖∑ y, conj (A y j) * v y‖^2) ≤ 4 * ∑ y, ‖v y‖^2 := by
  let x (j : J) := ∑ y, conj (A y j) * v y
  let f (y : Y) := ∑ j, A y j * x j
  let m := ∑ j, ‖x j‖^2
  have hm : 0 ≤ m := sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : (∑ y, conj (f y) * v y) = (m : ℂ) := by
    calc
      _ = ∑ j, conj (x j) * x j := by
        have hp (y : Y) : conj (f y) * v y =
            ∑ j, conj (x j) * (conj (A y j) * v y) := by
          rw [show f y = ∑ j, A y j * x j from rfl, map_sum, sum_mul]
          exact sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
        simp only [hp]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
      _ = _ := by
        unfold m
        rw [Complex.ofReal_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc := Walsh.cauchy univ (fun y ↦ conj (f y)) v
  rw [he, Complex.norm_real, Real.norm_of_nonneg hm] at hc
  simp only [Complex.norm_conj] at hc
  by_cases hp : 0 < m
  · apply le_of_mul_le_mul_left _ hp
    change m * m ≤ m * _
    rw [← sq]
    exact hc.trans ((mul_le_mul_of_nonneg_right (h x) (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq
      (by unfold m; ring))
  exact (le_of_not_gt hp).trans (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _))

end Dual

variable {B I H X T U N L R : Type}
variable [Fintype L] [DecidableEq L] [Fintype R] [Fintype N]

lemma block_energy {M : N → L × R → ℝ} (h : Bounded M) (τ : L) (v : R → ℂ) :
    ∑ n, ‖cblock M τ v n‖^2 ≤ 4 * ∑ k, ‖v k‖^2 := by
  let x (j : L × R) := if j.1 = τ then v j.2 else 0
  have he (n : N) : cmv M x n = cblock M τ v n := by
    rw [cmv, Fintype.sum_prod_type, sum_eq_single τ]
    · simp [x,cblock]
    · intro i _ hi
      simp [x,hi]
    · simp
  have hx : ∑ j, ‖x j‖^2 = ∑ k, ‖v k‖^2 := by
    rw [Fintype.sum_prod_type, sum_eq_single τ]
    · simp [x]
    · intro i _ hi
      simp [x,hi]
    · simp
  simpa only [he,hx] using h.complex x

variable [Fintype H] [Fintype T] [Fintype U] [DecidableEq U] [DecidableEq X]
variable {b : B × I → H → ℝ} {S : B × I → X → T → U → ℝ}
variable {C : B × I → N → L × R → ℝ}

omit [Fintype T] [Fintype U] [DecidableEq U] [DecidableEq X] in
lemma scalar_energy (hb : ScalarFrame b) (a : B × I) :
    (∑ h, ‖(b a h : ℂ)‖^2) = 1 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [sq, hb.unit]

theorem class_bound (hb : ScalarFrame b) (hS : SeedData S)
    (a : B × I) (s : X) (τ : L) (hC : Bounded (C a)) (v : U × R → ℂ) :
    (∑ z, ‖frameAction b S C a s τ v z‖^2) ≤ 4 * ∑ j, ‖v j‖^2 := by
  let u := liftVector (S a s) v
  have he : (∑ z, ‖frameAction b S C a s τ v z‖^2) =
      ∑ p, ∑ n, ‖cblock (C a) τ (fun k ↦ u k p) n‖^2 := by
    simp only [Fintype.sum_prod_type,frame_action_factor,norm_mul,mul_pow,← mul_sum,← sum_mul,
      scalar_energy hb,one_mul,u]
  rw [he, ← hS.lift_energy a s v]
  refine (sum_le_sum (s := univ) (fun p _ ↦ block_energy hC τ (fun k ↦ u k p))).trans_eq ?_
  rw [← mul_sum, sum_comm]
  simp only [u, EuclideanSpace.norm_sq_eq]

/-- Uniform operator norm at most four for every class cross Gram
matrix, also when the two classes coincide. -/
theorem frame_gram_bound (hb : ScalarFrame b) (hS : SeedData S)
    (a : B × I) (s : X) (τ : L) (g : B × I) (t : X) (υ : L)
    (ha : Bounded (C a)) (hg : Bounded (C g)) (v : U × R → ℂ) :
    (∑ j, ‖∑ k, frameGram b S C a s τ g t υ j k * v k‖^2) ≤ 16 * ∑ k, ‖v k‖^2 := by
  simp only [frame_gram_apply]
  refine (adjoint_energy (frameEntry b S C a s τ) (class_bound hb hS a s τ ha)
    (frameAction b S C g t υ v)).trans ?_
  exact (mul_le_mul_of_nonneg_left (class_bound hb hS g t υ hg v) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.class_bound
#print axioms ExplicitRIP.SignList.frame_gram_bound

