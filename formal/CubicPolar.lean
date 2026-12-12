import CubicRank

/-! # The third binary difference is the determinant -/

open Module Finset ExplicitRIP.Walsh LinearMap

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2

section
variable {V : Type} [AddCommGroup V]

def dOne (f : V → k) (v x : V) := f (x+v) + f x

def dTwo (f : V → k) (x v w : V) := f (x+v+w) + f (x+v) + f (x+w) + f x

lemma dTwo_sym (f : V → k) (x v w : V) : dTwo f x v w = dTwo f x w v := by
  unfold dTwo
  rw [add_right_comm x v w, add_right_comm _ (f (x+v))]

lemma dTwo_add (f : V → k) (x v w u : V) :
    dTwo f x v (w+u) = dTwo f x v w + dTwo f (x+w) v u := by
  unfold dTwo
  rw [← add_assoc x w u, ← add_assoc (x+v) w u, add_right_comm x w v]
  have ht : (2 : k) = 0 := by decide
  linear_combination -(f (x+v+w) + f (x+w)) * ht

lemma dTwo_dOne (f : V → k) (x v w u : V) :
    dTwo (dOne f v) x w u = dTwo f (x+v) w u + dTwo f x w u := by
  unfold dTwo dOne
  rw [add_right_comm (x+w) u v, add_right_comm x w v, add_right_comm x u v]
  ac_rfl

end

variable {E : Type} [Field E]

def det3 (v x y : Fin 3 → E) : E :=
  v 0*x 1*y 2 + v 0*x 2*y 1 + v 1*x 0*y 2 + v 1*x 2*y 0 + v 2*x 0*y 1 + v 2*x 1*y 0

lemma det3_flip (v x y : Fin 3 → E) : det3 v x y = det3 v y x := by
  unfold det3
  ring

lemma det3_swap (v x y : Fin 3 → E) : det3 v x y = det3 x v y := by
  unfold det3
  ring

lemma det3_add (v x y z : Fin 3 → E) : det3 v (x+y) z = det3 v x z + det3 v y z := by
  simp only [det3, Pi.add_apply]
  ring

lemma det3_smul (v x y : Fin 3 → E) (a : E) : det3 v (a • x) y = a * det3 v x y := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]
  ring

variable [CharP E 2]

lemma det3_self (v x : Fin 3 → E) : det3 v x x = 0 := by
  unfold det3
  ring_nf
  simp [CharTwo.two_eq_zero]

lemma det3_matrix (x y z : Fin 3 → E) :
    det3 x y z = (Matrix.of ![x,y,z]).det := by
  rw [Matrix.det_fin_three]
  simp [det3, CharTwo.sub_eq_add]

private def fourE (a b c d : E) := a+b+c+d

omit [CharP E 2] in
private lemma four_add (a b c d x y z w : E) :
    fourE (a+x) (b+y) (c+z) (d+w) = fourE a b c d + fourE x y z w := by
  unfold fourE
  ac_rfl

private lemma four_zero : (4 : E) = 0 := by
  rw [show (4 : E) = 2+2 by norm_num, CharTwo.add_self_eq_zero]

private lemma four_power (a x y : E) (i : ℕ) :
    fourE ((a+x+y)^(2^i+1)) ((a+x)^(2^i+1)) ((a+y)^(2^i+1)) (a^(2^i+1)) =
      x^(2^i)*y + y^(2^i)*x := by
  simp only [fourE, pow_succ, add_pow_char_pow _ _ 2 i]
  ring_nf
  simp only [four_zero, CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]

private def productDiff (x u v : Fin 3 → E) : E :=
  fourE ((x 0+u 0+v 0)*(x 1+u 1+v 1)*(x 2+u 2+v 2))
    ((x 0+u 0)*(x 1+u 1)*(x 2+u 2)) ((x 0+v 0)*(x 1+v 1)*(x 2+v 2))
    (x 0*x 1*x 2)

set_option maxHeartbeats 1000000 in
private lemma productDiff_translate (x t u v : Fin 3 → E) :
    productDiff (x+t) u v + productDiff x u v = det3 t u v := by
  simp only [productDiff, fourE, Pi.add_apply, det3]
  ring_nf
  have h8 : (8 : E) = 0 := by
    rw [show (8 : E) = 4+4 by norm_num, CharTwo.add_self_eq_zero]
  simp only [h8, four_zero, CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]

private lemma cubic_diff (x u v : Fin 3 → E) :
    fourE (cubic (x+u+v)) (cubic (x+u)) (cubic (x+v)) (cubic x) =
      productDiff x u v + (u 0^(2^4)*v 0 + v 0^(2^4)*u 0) +
        (u 1^(2^3)*v 1 + v 1^(2^3)*u 1) + (u 2^(2^2)*v 2 + v 2^(2^2)*u 2) := by
  simp only [cubic, Pi.add_apply, four_add]
  rw [← four_power, ← four_power, ← four_power]
  rfl

variable [Algebra k E]

def phaseBit (ℓ : E →ₗ[k] k) (x : Fin 3 → E) := ℓ (cubic x)

omit [CharP E 2] in
lemma phaseBit_diff (ℓ : E →ₗ[k] k) (x u v : Fin 3 → E) :
    dTwo (phaseBit ℓ) x u v = ℓ (cubic (x+u+v) + cubic (x+u) + cubic (x+v) + cubic x) := by
  simp only [dTwo, phaseBit, map_add]

/-- Full polarization, at an arbitrary base point. -/
lemma polarization (ℓ : E →ₗ[k] k) (x t u v : Fin 3 → E) :
    dTwo (phaseBit ℓ) (x+t) u v + dTwo (phaseBit ℓ) x u v = ℓ (det3 t u v) := by
  rw [phaseBit_diff, phaseBit_diff, ← map_add]
  change ℓ (fourE _ _ _ _ + fourE _ _ _ _) = _
  rw [cubic_diff, cubic_diff]
  have h (a b c : E) : a+c+(b+c) = a+b := by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [h, h, h, productDiff_translate]

omit [CharP E 2] in
def polar (ℓ : E →ₗ[k] k) (v : Fin 3 → E) : LinearMap.BilinForm k (Fin 3 → E) :=
  LinearMap.mk₂ k (fun x y ↦ ℓ (det3 v x y))
    (fun x y z ↦ by rw [det3_add, map_add])
    (fun a x y ↦ by
      rcases (show ∀ c : k, c = 0 ∨ c = 1 by decide) a with rfl|rfl <;> simp [det3])
    (fun x y z ↦ by rw [det3_flip, det3_add, det3_flip v y, det3_flip v z, map_add])
    (fun a x y ↦ by
      rcases (show ∀ c : k, c = 0 ∨ c = 1 by decide) a with rfl|rfl <;> simp [det3])

omit [CharP E 2] in
lemma polar_sym (ℓ : E →ₗ[k] k) (v : Fin 3 → E) : (polar ℓ v).IsSymm :=
  ⟨fun x y ↦ congrArg ℓ (det3_flip v x y)⟩

omit [CharP E 2] in
lemma polar_apply (ℓ : E →ₗ[k] k) (v x y : Fin 3 → E) :
    polar ℓ v x y = ℓ (det3 v x y) := rfl

lemma dOne_polar (ℓ : E →ₗ[k] k) (x t u v : Fin 3 → E) :
    dTwo (dOne (phaseBit ℓ) t) x u v = polar ℓ t u v := by
  rw [dTwo_dOne, polarization, polar_apply]

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.dOne_polar
#print axioms ExplicitRIP.Cubic.polarization
#print axioms ExplicitRIP.Cubic.det3_matrix
