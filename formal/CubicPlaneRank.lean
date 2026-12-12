import CubicPolar
import CubicPlane
import CubicAxes

/-! # Rank after restricting the plane to a binary subspace

The third difference vanishes on the plane, so second differences are
independent of the base point there. A retraction extends their symmetric
bilinear form to the ambient space. Only its restriction to the plane enters
the radical and rank estimates.
-/

open Module ExplicitRIP.Walsh

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2

variable {E : Type} [Field E] [Algebra k E] [CharP E 2]

/-- The polar form on an affine plane extends to a symmetric binary form. -/
lemma plane_polar (H : Submodule E (Fin 3 → E)) (hH : finrank E H = 2)
    (x₀ : Fin 3 → E) (ℓ : E →ₗ[k] k) :
    ∃ B : LinearMap.BilinForm k (Fin 3 → E), B.IsSymm ∧
      ∀ x ∈ H, ∀ u ∈ H, ∀ v ∈ H, dTwo (phaseBit ℓ) (x₀+x) u v = B u v := by
  have stable (x u v : Fin 3 → E) (hx : x ∈ H) (hu : u ∈ H) (hv : v ∈ H) :
      dTwo (phaseBit ℓ) (x₀+x) u v = dTwo (phaseBit ℓ) x₀ u v := by
    rw [← CharTwo.add_eq_zero, polarization, det3_matrix, det_plane_zero H hH x u v hx hu hv,
      map_zero]
  let K := H.restrictScalars k
  obtain ⟨p, hp⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  let P := K.subtype.comp p
  have hP (u : Fin 3 → E) : P u ∈ H := (p u).property
  have hfix (u : Fin 3 → E) (hu : u ∈ H) : P u = u := by
    have hp' : p (K.subtype ⟨u, hu⟩) = ⟨u, hu⟩ := by
      rw [← LinearMap.comp_apply, hp, LinearMap.id_apply]
    exact congrArg K.subtype hp'
  let f (u v : Fin 3 → E) := dTwo (phaseBit ℓ) x₀ (P u) (P v)
  have hsym (u v) : f u v = f v u := dTwo_sym _ _ _ _
  have hadd (u v w) : f u (v+w) = f u v + f u w := by
    unfold f
    rw [map_add, dTwo_add, stable (P v) (P u) (P w) (hP _) (hP _) (hP _)]
  have hsmul (a : k) (u v) : f u (a • v) = a • f u v := by
    rcases (show ∀ a : k, a = 0 ∨ a = 1 by decide) a with rfl | rfl
    · simp [f, dTwo, CharTwo.add_self_eq_zero]
    · simp
  let B := LinearMap.mk₂ k f
    (fun u v w ↦ by rw [hsym, hadd, hsym w u, hsym w v])
    (fun a u v ↦ by rw [hsym, hsmul, hsym v u]) hadd hsmul
  refine ⟨B, ⟨hsym⟩, fun x hx u hu v hv ↦ ?_⟩
  change _ = dTwo _ _ (P u) (P v)
  rw [hfix u hu, hfix v hv, stable x u v hx hu hv]

variable [Fintype E]

/-- Restriction to W costs at most twice its binary codimension in the plane. -/
theorem plane_rank (H : Submodule E (Fin 3 → E)) (hH : finrank E H = 2)
    (x₀ : Fin 3 → E) (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0)
    (W : Submodule k (Fin 3 → E)) (hW : W ≤ H.restrictScalars k) :
    ∃ B : LinearMap.BilinForm k (Fin 3 → E),
      (∀ x ∈ W, ∀ u ∈ W, ∀ v ∈ W, dTwo (phaseBit ℓ) (x₀+x) u v = B u v) ∧
      2*finrank k W ≤ brank B W + 2*finrank k E + 15 := by
  obtain ⟨B, hsym, hB⟩ := plane_polar H hH x₀ ℓ
  refine ⟨B, fun x hx u hu v hv ↦ hB x (hW hx) u (hW hu) v (hW hv), ?_⟩
  let K := H.restrictScalars k
  have hdim : finrank k K = 2*finrank k E := by
    change finrank k H = _
    rw [← Module.finrank_mul_finrank k E H, hH, mul_comm]
  have hrad : finrank k (rad B K) ≤ 15 := by
    apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    rw [← card_pts]
    refine plane_radical H hH x₀ ℓ hℓ _ (fun x hx ↦ (mem_rad.mp (mem_pts.mp hx)).1) ?_
    intro x hx y hy
    obtain ⟨hxH, hxy⟩ := mem_rad.mp (mem_pts.mp hx)
    have hb := hB 0 H.zero_mem x hxH y hy
    rw [add_zero, phaseBit_diff, hsym.eq, hxy y hy] at hb
    exact hb
  change W ≤ K at hW
  have hl := rank_loss hsym hW
  have hr := rank_rad B K
  omega

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.plane_rank
