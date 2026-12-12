import CubicAxisBase
import CubicRectangle

/-!
# Axis sections and rectangular witnesses

Use the first two coordinate directions as a plane and intersect it with
W. The second coordinate on this section and the third coordinate on W
supply the sides of the rectangle. Both the dimension count and the rank
estimate are made before passing to the projected spaces.
-/

open Module LinearMap

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2
variable {E : Type} [Field E] [Algebra k E]
variable (b : Basis (Fin 3) E (Fin 3 → E))

private lemma axis_kernel_eq (W : Submodule k (Fin 3 → E)) :
    (W ⊓ ker (coordK b 2)) ⊓ ker (coordK b 1) =
      (axisSpace W (b 0)).map (axis (b 0)) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hx₂⟩, hx₁⟩
    have he := coords b x
    rw [mem_ker.mp hx₁, mem_ker.mp hx₂, zero_smul, zero_smul, add_zero, add_zero] at he
    refine Submodule.mem_map.mpr ⟨coordK b 0 x, mem_axis.mpr ?_, he.symm⟩
    rwa [← he]
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
    refine ⟨⟨mem_axis.mp ha, ?_⟩, ?_⟩ <;> simp [mem_ker, axis_apply, coord_axis]

variable [CharP E 2]

private def axisFunctional (ℓ : E →ₗ[k] k) : E →ₗ[k] k :=
  ℓ.comp (LinearMap.mul k E (det3 (b 0) (b 1) (b 2)))

private lemma axisFunctional_ne (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0) : axisFunctional b ℓ ≠ 0 := by
  have hδ : det3 (b 0) (b 1) (b 2) ≠ 0 := by
    rw [det3_matrix]
    exact det_axes_ne b
  intro h
  apply hℓ
  ext y
  have he := LinearMap.congr_fun h (y / det3 (b 0) (b 1) (b 2))
  change ℓ (det3 (b 0) (b 1) (b 2) * (y / det3 (b 0) (b 1) (b 2))) = 0 at he
  rwa [mul_div_cancel₀ _ hδ] at he

/-- In the plane where the third coordinate is zero, only one term
of the determinant survives. -/
private lemma axis_polar_rect (ℓ : E →ₗ[k] k) (z : E)
    (x y : Fin 3 → E) (hx : coordK b 2 x = 0) :
    polar ℓ (z • b 0) x y = axisFunctional b ℓ (z * coordK b 1 x * coordK b 2 y) := by
  have hdiag (u v : Fin 3 → E) : det3 u u v = 0 := by
    rw [det3_flip, det3_swap, det3_self]
  have h₁ := congrArg (fun t ↦ det3 (b 0) t y) (coords b x)
  rw [hx, zero_smul, add_zero, det3_add, det3_smul, det3_smul, hdiag,
    mul_zero, zero_add] at h₁
  have h₂ := congrArg (fun t ↦ det3 (b 0) t (b 1)) (coords b y)
  rw [det3_add, det3_add, det3_smul, det3_smul, det3_smul, hdiag,
    det3_self, mul_zero, mul_zero, zero_add, zero_add] at h₂
  change ℓ (det3 (z • b 0) x y) =
    ℓ (det3 (b 0) (b 1) (b 2) * (z * coordK b 1 x * coordK b 2 y))
  rw [det3_swap, det3_smul, det3_swap, h₁, det3_flip _ _ y, h₂, det3_flip _ (b 2)]
  congr 1
  ring

variable [Fintype E]

omit [CharP E 2] in
/-- Applying the same projection to T ≤ U cannot increase the codimension. -/
private lemma axis_projection_loss (U T : Submodule k (Fin 3 → E))
    (f : (Fin 3 → E) →ₗ[k] E) (ht : T ≤ U) {l : ℕ}
    (h : 2 * finrank k U ≤ l + 2 * finrank k T) :
    2 * finrank k (U.map f) ≤ l + 2 * finrank k (T.map f) := by
  have hU := map_dim f U
  have hT := map_dim f T
  have hk := Submodule.finrank_mono (show T ⊓ ker f ≤ U ⊓ ker f from inf_le_inf_right _ ht)
  omega

/-- The same rectangle works for every scalar z. Its left kernel has
codimension at most half the rank of the full polar form on W. -/
theorem axis_rectangle (W : Submodule k (Fin 3 → E)) (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0) :
    ∃ (A B : Submodule k E) (τ : E →ₗ[k] k), τ ≠ 0 ∧
      finrank k (axisSpace W (b 1)) ≤ finrank k A ∧
      finrank k (axisSpace W (b 2)) ≤ finrank k B ∧
      finrank k (axisSpace W (b 0)) + finrank k A + finrank k B = finrank k W ∧
      ∀ z : E, z ≠ 0 → ∃ A' : Submodule k E, A' ≤ A ∧
        2 * finrank k A ≤ brank (polar ℓ (z • b 0)) W + 2 * finrank k A' ∧
        ∀ x ∈ A', ∀ y ∈ B, τ (z*x*y) = 0 := by
  let U := W ⊓ ker (coordK b 2)
  let A := U.map (coordK b 1)
  let B := W.map (coordK b 2)
  refine ⟨A, B, axisFunctional b ℓ, axisFunctional_ne b ℓ hℓ, ?_, ?_, ?_, ?_⟩
  · apply Submodule.finrank_mono
    intro a ha
    refine Submodule.mem_map.mpr ⟨a • b 1, ⟨mem_axis.mp ha, ?_⟩, ?_⟩ <;>
      simp [mem_ker, coord_axis]
  · apply Submodule.finrank_mono
    intro a ha
    exact Submodule.mem_map.mpr ⟨a • b 2, mem_axis.mp ha, by simp [coord_axis]⟩
  · have hA := map_dim (coordK b 1) U
    have hB := map_dim (coordK b 2) W
    have hK : U ⊓ ker (coordK b 1) = (axisSpace W (b 0)).map (axis (b 0)) :=
      axis_kernel_eq b W
    rw [hK, map_dim_inj (f := axis (b 0)) (axis_inj (E := E) (b.ne_zero 0))] at hA
    change finrank k A + finrank k (axisSpace W (b 0)) = finrank k U at hA
    change finrank k B + finrank k U = finrank k W at hB
    omega
  · intro z _
    let P := polar ℓ (z • b 0)
    have hi : U ≤ P.orthogonal U := by
      intro x hx y hy
      rw [show P = polar ℓ (z • b 0) from rfl,
        axis_polar_rect b ℓ z y x (mem_ker.mp hy.2), mem_ker.mp hx.2, mul_zero, map_zero]
    have hr := isotropic_bound (polar_sym ℓ (z • b 0)) (show U ≤ W from inf_le_left) hi
    let T := U ⊓ rad P W
    have ht : T ≤ U := inf_le_left
    refine ⟨T.map (coordK b 1), Submodule.map_mono ht,
      axis_projection_loss U T (coordK b 1) ht hr, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hy
    rw [← axis_polar_rect b ℓ z u v (mem_ker.mp hu.1.2), (polar_sym ℓ _).eq]
    exact hu.2.2 _ hv

/-- The first axis section loses at most half the rank from the
codimension predicted by the two other coordinates. -/
theorem axis_lower (W : Submodule k (Fin 3 → E)) (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0)
    (z : E) (hz : z ≠ 0) :
    2 * finrank k W ≤ 2 * finrank k E + 2 * finrank k (axisSpace W (b 0)) +
      brank (polar ℓ (z • b 0)) W := by
  obtain ⟨A, B, τ, ht, -, -, hs, hp⟩ := axis_rectangle b W ℓ hℓ
  obtain ⟨A', -, hd, hpair⟩ := hp z hz
  have hi := rectangle_dim_le A' B τ ht hz hpair
  omega

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.axis_rectangle
#print axioms ExplicitRIP.Cubic.axis_lower
