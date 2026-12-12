import CubicBase

/-!
# Restricted radicals and totally isotropic subspaces

We use the ambient model of a radical. This avoids changing the type
of a vector when the forms and the subspaces vary simultaneously.
-/

open Module Finset ExplicitRIP.Walsh LinearMap

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2

variable {V : Type} [AddCommGroup V] [Module k V]

lemma card_pts [Fintype V] (W : Submodule k V) :
    (pts W).card = 2 ^ finrank k W := by
  classical
  unfold pts
  rw [Set.Finite.card_toFinset, Module.card_eq_pow_finrank (K := k), ZMod.card]
  rfl

def rad (B : LinearMap.BilinForm k V) (W : Submodule k V) := W ⊓ B.orthogonal W

lemma mem_rad {B : LinearMap.BilinForm k V} {W : Submodule k V} {x : V} :
    x ∈ rad B W ↔ x ∈ W ∧ ∀ y ∈ W, B y x = 0 := Iff.rfl

def brank (B : LinearMap.BilinForm k V) (W : Submodule k V) :=
  finrank k W - finrank k (rad B W)

lemma brank_le (B : LinearMap.BilinForm k V) (W : Submodule k V) :
    brank B W ≤ finrank k W := Nat.sub_le _ _

variable [FiniteDimensional k V]

lemma rank_rad (B : LinearMap.BilinForm k V) (W : Submodule k V) :
    brank B W + finrank k (rad B W) = finrank k W :=
  Nat.sub_add_cancel (Submodule.finrank_mono (show rad B W ≤ W from inf_le_left))

omit [FiniteDimensional k V] in
lemma finrank_comap_subtype (W U : Submodule k V) :
    finrank k (U.comap W.subtype) = finrank k ↥(W ⊓ U) := by
  rw [← W.finrank_map_subtype_eq, Submodule.map_comap_subtype]

/-- Orthogonality inside W, written with subspaces of the ambient space. -/
theorem orth_formula {B : LinearMap.BilinForm k V} (hs : B.IsSymm)
    {U W : Submodule k V} (hu : U ≤ W) :
    finrank k U + finrank k ↥(W ⊓ B.orthogonal U) =
      finrank k W + finrank k ↥(U ⊓ rad B W) := by
  have ho : (B.restrict W).orthogonal (U.comap W.subtype) =
      (B.orthogonal U).comap W.subtype := by
    ext x
    constructor
    · intro hx y hy
      exact hx ⟨y, hu hy⟩ hy
    · intro hx y hy
      exact hx y hy
  have hk : ker (B.restrict W) = (B.orthogonal W).comap W.subtype := by
    ext x
    rw [mem_ker, LinearMap.ext_iff]
    constructor
    · intro hx y hy
      rw [hs.eq]
      exact hx ⟨y, hy⟩
    · intro hx y
      exact (hs.eq x y).trans (hx y y.2)
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B.restrict W) (U.comap W.subtype)
  rw [ho, hk, ← Submodule.comap_inf, finrank_comap_subtype, finrank_comap_subtype,
    finrank_comap_subtype, inf_eq_right.mpr hu, ← inf_assoc, inf_eq_right.mpr hu] at h
  rw [rad, ← inf_assoc, inf_eq_left.mpr hu]
  exact h

theorem isotropic_bound {B : LinearMap.BilinForm k V} (hs : B.IsSymm)
    {U W : Submodule k V} (hu : U ≤ W) (hi : U ≤ B.orthogonal U) :
    2 * finrank k U ≤ brank B W + 2 * finrank k ↥(U ⊓ rad B W) := by
  have hsub : U ⊔ rad B W ≤ W ⊓ B.orthogonal U :=
    sup_le (le_inf hu hi) (inf_le_inf_left W (B.orthogonal_le hu))
  have h := Submodule.finrank_mono hsub
  have hd := U.finrank_sup_add_finrank_inf_eq (rad B W)
  have he := orth_formula hs hu
  have hr := rank_rad B W
  omega

/-- Deleting a codimension d subspace costs at most 2d in rank.
The sharper version also accounts for the old radical kept inside U. -/
theorem restrict_bound {B : LinearMap.BilinForm k V} (hs : B.IsSymm)
    {U W : Submodule k V} (hu : U ≤ W) :
    2 * finrank k U + finrank k (rad B W) ≤
      brank B U + finrank k W + 2 * finrank k ↥(U ⊓ rad B W) := by
  have hsub : rad B U ⊔ rad B W ≤ W ⊓ B.orthogonal U :=
    sup_le (inf_le_inf_right _ hu) (inf_le_inf_left W (B.orthogonal_le hu))
  have h := Submodule.finrank_mono hsub
  have hd := (rad B U).finrank_sup_add_finrank_inf_eq (rad B W)
  have he := orth_formula hs hu
  have hr := rank_rad B U
  have hi := Submodule.finrank_mono
    (show rad B U ⊓ rad B W ≤ U ⊓ rad B W from inf_le_inf_right _ inf_le_left)
  omega

lemma rank_loss {B : LinearMap.BilinForm k V} (hs : B.IsSymm)
    {U W : Submodule k V} (hu : U ≤ W) :
    brank B W + 2 * finrank k U ≤ brank B U + 2 * finrank k W := by
  have h := restrict_bound hs hu
  have hd := Submodule.finrank_mono (show U ⊓ rad B W ≤ rad B W from inf_le_right)
  have hr := rank_rad B W
  omega

/-- The dimension of a projected subspace, including its collapsed part. -/
theorem map_dim {V' : Type} [AddCommGroup V'] [Module k V']
    (f : V →ₗ[k] V') (U : Submodule k V) :
    finrank k (U.map f) + finrank k ↥(U ⊓ ker f) = finrank k U := by
  have h := (f.domRestrict U).finrank_range_add_finrank_ker
  have hk : ker (f.domRestrict U) = (ker f).comap U.subtype := by ext; rfl
  have hr : LinearMap.range (f.domRestrict U) = U.map f := by
    ext x
    rw [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, y.2, hy⟩, fun ⟨y, hy, he⟩ ↦ ⟨⟨y, hy⟩, he⟩⟩
  rw [hr, hk, finrank_comap_subtype] at h
  exact h

lemma map_dim_inj {V' : Type} [AddCommGroup V'] [Module k V']
    {f : V →ₗ[k] V'} (hf : Function.Injective f) (U : Submodule k V) :
    finrank k (U.map f) = finrank k U := by
  have h := map_dim f U
  have hker : ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  rw [hker, inf_bot_eq, finrank_bot, add_zero] at h
  exact h

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.isotropic_bound
#print axioms ExplicitRIP.Cubic.restrict_bound
#print axioms ExplicitRIP.Cubic.map_dim
