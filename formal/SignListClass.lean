import AssemblyTensor
import RipBase

/-!
# Unitary right factors on the common coordinates

A separate class matrix acts on each column of the coefficient array.
It preserves the full input energy, and pairing two outputs gives the
cross Gram form with all auxiliary frame coordinates left intact.
-/

open Finset Real ExplicitRIP.Assembly
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

variable {K X L Z J Y : Type} [Fintype Z]

structure ClassData [DecidableEq Z] (D : K → X → L → Z → Z → ℂ) : Prop where
  flat : ∀ a s τ p x, D a s τ p x = (↑(√(Fintype.card Z : ℝ)) : ℂ)⁻¹ ∨
    D a s τ p x = -(↑(√(Fintype.card Z : ℝ)) : ℂ)⁻¹
  orth : ∀ a s τ x y, (∑ p, conj (D a s τ p x) * D a s τ p y) = if x = y then 1 else 0

/-- Apply one common matrix independently in every frame coordinate. -/
def classMap (D : Z → Z → ℂ) (f : Z → J → ℂ) (p : Z) (j : J) :=
  ∑ x, D p x * f x j

lemma sum_norm_complex (f : Z → ℂ) :
    (↑(∑ z, ‖f z‖^2) : ℂ) = ∑ z, conj (f z) * f z := by
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun z _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma class_dot (D E : Z → Z → ℂ) (f g : Z → ℂ) :
    (∑ p, conj (∑ x, D p x * f x) * (∑ y, E p y * g y)) =
      ∑ x, ∑ y, (∑ p, conj (D p x) * E p y) * (conj (f x) * g y) := by
  simp only [map_sum, sum_mul, mul_sum, map_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

lemma class_isometry [DecidableEq Z] {D : Z → Z → ℂ}
    (h : ∀ x y, (∑ p, conj (D p x) * D p y) = if x = y then 1 else 0)
    (f : Z → ℂ) :
    (∑ p, ‖∑ x, D p x * f x‖^2) = ∑ x, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [sum_norm_complex, sum_norm_complex, class_dot]
  simp [h, ite_mul]

variable [Fintype J]

theorem ClassData.energy [DecidableEq Z] {D : K → X → L → Z → Z → ℂ} (h : ClassData D)
    (a : K) (s : X) (τ : L) (f : Z → J → ℂ) :
    (∑ p, en (classMap (D a s τ) f p)) = ∑ x, en (f x) := by
  unfold en
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ class_isometry (h.orth a s τ) (fun x ↦ f x j)

lemma class_map_swap (A : Y → J → ℂ) (D : Z → Z → ℂ) (f : Z → J → ℂ) (p : Z) (z : Y) :
    (∑ j, A z j * classMap D f p j) = ∑ x, D p x * ∑ j, A z j * f x j := by
  simp only [classMap, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

variable [Fintype Y]

/-- Exact tensor product pairing before any estimates on the support. -/
theorem class_map_pair (A B : Y → J → ℂ) (D E : Z → Z → ℂ) (f g : Z → J → ℂ)
    (G : J → J → ℂ) (hG : ∀ u v : J → ℂ, gram G u v =
      ∑ z, conj (∑ j, A z j * u j) * (∑ k, B z k * v k)) :
    (∑ p, ∑ z, conj (∑ j, A z j * classMap D f p j) *
      (∑ k, B z k * classMap E g p k)) =
      ∑ x, ∑ y, (∑ p, conj (D p x) * E p y) * gram G (f x) (g y) := by
  simp only [class_map_swap]
  rw [sum_comm]
  simp_rw [class_dot]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ by rw [hG,mul_sum]

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.ClassData.energy
#print axioms ExplicitRIP.SignList.class_map_pair

