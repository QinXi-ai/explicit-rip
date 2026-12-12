import RestrictedBatch
import Marking

/-! # The two coordinate systems for the Vandermonde directions -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Marking

variable {K κ : Type} [Field K] {m b : ℕ}

/-- Direction in the coordinate system of the line transform. -/
def graphDir (g a : K) (U : Submodule K (V K m)) : AddSubgroup (Plane K m) where
  carrier := {x | x.1 = (a+g) • x.2 ∧ x.2 ∈ U}
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨by simp only [Prod.fst_add, Prod.snd_add, hx, hy, smul_add], U.add_mem hx' hy'⟩
  zero_mem' := ⟨by simp, U.zero_mem⟩
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    exact ⟨by simp only [Prod.fst_neg, Prod.snd_neg, hx, smul_neg], U.neg_mem hx'⟩

def dirBasis (φ : Blocks b κ K ≃ₗ[K] V K m) (a : K) : (κ → K) →ₗ[K] V K m where
  toFun u := φ (evenBlocks b a u)
  map_add' u v := by
    rw [← map_add]
    congr 1
    ext j k
    simp [evenBlocks, mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext j k
    simp [evenBlocks, mul_left_comm]

def dirSpace (φ : Blocks b κ K ≃ₗ[K] V K m) (a : K) := LinearMap.range (dirBasis φ a)

lemma dirBasis_injective (φ : Blocks b κ K ≃ₗ[K] V K m) (hb : 0 < b) (a : K) :
    Function.Injective (dirBasis φ a) := by
  intro u v he
  have h : evenBlocks b a u = evenBlocks b a v := φ.injective he
  funext k
  simpa [evenBlocks] using congrFun (congrFun h ⟨0,hb⟩) k

lemma card_dirSpace [Fintype K] [Fintype κ] (φ : Blocks b κ K ≃ₗ[K] V K m)
    (hb : 0 < b) (a : K) :
    Fintype.card (dirSpace φ a) = Fintype.card K ^ Fintype.card κ := by
  rw [← Nat.card_eq_fintype_card]
  let e := LinearEquiv.ofInjective (dirBasis φ a) (dirBasis_injective φ hb a)
  unfold dirSpace
  rw [Nat.card_congr e.symm.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun]

/-- Directness transfers through the fixed block-coordinate isomorphism.
This permits the use of the same subspaces in both arguments. -/
theorem graphDir_independent (φ : Blocks b κ K ≃ₗ[K] V K m) (g : K) (D : Finset K) :
    IndependentDirections D (fun a ↦ graphDir g a (dirSpace φ a)) (2*b) := by
  intro d hd hi v hv hs
  let e := φ.symm.prodCongr φ.symm
  have hmap (j) : e (v j) ∈ slopeDirection b κ g (d j) := by
    obtain ⟨he,hu⟩ := hv j
    obtain ⟨u,hu⟩ := hu
    apply mem_slopeDirection.mpr
    refine ⟨u,?_⟩
    change φ (evenBlocks b (d j) u) = (v j).2 at hu
    change _ = (φ.symm (v j).1, φ.symm (v j).2)
    rw [he, ← hu, map_smul, LinearEquiv.symm_apply_apply]
  have hsum : ∑ j, e (v j) = 0 := by rw [← map_sum, hs, map_zero]
  have hh := slopeDirection_independent b κ g D d hd hi _ hmap hsum
  exact fun j ↦ e.injective ((hh j).trans (map_zero e).symm)

theorem mark_planes [Fintype K] [DecidableEq K] {R : ℕ}
    (φ : Blocks b κ K ≃ₗ[K] V K m) (S : Finset (Plane K m)) (D : Finset K) (g : K)
    (hb : 0 < b) (hR : 0 < R) (hsmall : S.card * Fintype.card K^(2*b) < R^(2*b)) :
    ∃ M : Plane K m → Finset K, (∀ x, M x ⊆ D ∧ (M x).card < 2*b) ∧
      (∀ x ∉ S, M x = ∅) ∧
      ∀ a ∈ D, ∀ y, (S.filter (fun x ↦ x-y ∈ graphDir g a (dirSpace φ a) ∧
        a ∉ M x)).card < R :=
  mark_cosets S D _ (by positivity) hR (card_le_univ D) hsmall (graphDir_independent φ g D)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.card_dirSpace
#print axioms ExplicitRIP.Geometry.graphDir_independent
#print axioms ExplicitRIP.Geometry.mark_planes
