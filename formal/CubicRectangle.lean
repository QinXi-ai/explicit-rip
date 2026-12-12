import CubicRank
import CubicRatio

/-!
# From rectangular pairings to a ratio set

For each nonzero z, the pairing (x,y) ↦ τ(zxy) is nondegenerate on the
ambient field. Orthogonal complements let us put the smaller of the two
subspaces first. Dividing the multipliers by a fixed μ then gives the
set containing zero and one required by the ratio argument.
-/

open Module Finset

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2
variable {E : Type} [Field E] [Fintype E] [Algebra k E]

private def rectPair (τ : E →ₗ[k] k) (z : E) : LinearMap.BilinForm k E where
  toFun x := τ.comp (LinearMap.mul k E (z*x))
  map_add' x y := by
    ext a
    change τ (z*(x+y)*a) = τ (z*x*a) + τ (z*y*a)
    rw [mul_add, add_mul, map_add]
  map_smul' t x := by
    ext a
    change τ (z*(t • x)*a) = t • τ (z*x*a)
    rw [mul_smul_comm, smul_mul_assoc, map_smul]

private lemma rectPair_dim (τ : E →ₗ[k] k) (ht : τ ≠ 0) {z : E} (hz : z ≠ 0)
    (U : Submodule k E) :
    finrank k U + finrank k ((rectPair τ z).orthogonal U) = finrank k E := by
  have hk : LinearMap.ker (rectPair τ z) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    apply ht
    ext y
    have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (y / (z*x))
    change τ (z*x*(y/(z*x))) = 0 at he
    rwa [mul_div_cancel₀ _ (mul_ne_zero hz hx0)] at he
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := rectPair τ z) U
  rwa [hk, inf_bot_eq, finrank_bot, add_zero] at h

/-- Orthogonal sides of a rectangle fit in the ambient dimension. -/
theorem rectangle_dim_le (A B : Submodule k E) (τ : E →ₗ[k] k) (ht : τ ≠ 0)
    {z : E} (hz : z ≠ 0) (hp : ∀ x ∈ A, ∀ y ∈ B, τ (z*x*y) = 0) :
    finrank k A + finrank k B ≤ finrank k E := by
  have hB : B ≤ (rectPair τ z).orthogonal A := fun _ hy x hx ↦ hp x hx _ hy
  exact (Nat.add_le_add_left (Submodule.finrank_mono hB) _).trans_eq (rectPair_dim τ ht hz A)

/-- The loss of dimension on the B side is bounded by the same number
as on the A side. -/
private lemma rect_flip (A B : Submodule k E) (τ : E →ₗ[k] k) (ht : τ ≠ 0)
    {z : E} (hz : z ≠ 0) {l : ℕ}
    (hp : ∃ A' : Submodule k E, A' ≤ A ∧ 2 * finrank k A ≤ l + 2 * finrank k A' ∧
      ∀ x ∈ A', ∀ y ∈ B, τ (z*x*y) = 0) :
    ∃ B' : Submodule k E, B' ≤ B ∧ 2 * finrank k B ≤ l + 2 * finrank k B' ∧
      ∀ y ∈ B', ∀ x ∈ A, τ (z*y*x) = 0 := by
  obtain ⟨A', hsub, hdim, hpair⟩ := hp
  let P := rectPair τ z
  have hB : B ≤ P.orthogonal A' := fun _ hy x hx ↦ hpair x hx _ hy
  have hle : B ⊔ P.orthogonal A ≤ P.orthogonal A' :=
    sup_le hB (P.orthogonal_le hsub)
  refine ⟨B ⊓ P.orthogonal A, inf_le_left, ?_, ?_⟩
  · have hu := Submodule.finrank_mono hle
    have hi := B.finrank_sup_add_finrank_inf_eq (P.orthogonal A)
    have hA := rectPair_dim τ ht hz A
    have hA' := rectPair_dim τ ht hz A'
    unfold P at hu hi ⊢
    omega
  · intro y hy x hx
    rw [mul_right_comm]
    exact hy.2 x hx

/-- After normalization, the scaled image of A' lies in the fixed
orthogonal complement of B. -/
private lemma rect_normalize (A B : Submodule k E) (τ : E →ₗ[k] k)
    {μ z : E} (hμ : μ ≠ 0) (hz : z ≠ 0) {l : ℕ}
    (hp : ∃ A' : Submodule k E, A' ≤ A ∧ 2 * finrank k A ≤ l + 2 * finrank k A' ∧
      ∀ x ∈ A', ∀ y ∈ B, τ (z*x*y) = 0) :
    let C := (rectPair τ μ).orthogonal B
    2 * finrank k ↥(C ⊔ A.map (LinearMap.mul k E (z/μ))) ≤ 2 * finrank k C + l := by
  intro C
  obtain ⟨A', hsub, hdim, hpair⟩ := hp
  let f := LinearMap.mul k E (z/μ)
  have hi : Function.Injective f := fun _ _ he ↦ mul_left_cancel₀ (div_ne_zero hz hμ) he
  have hC : A'.map f ≤ C := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp ha
    intro y hy
    change τ (μ*y*(z/μ*x)) = 0
    rw [show μ*y*(z/μ*x) = μ*(z/μ)*x*y by ring, mul_div_cancel₀ _ hμ]
    exact hpair x hx y hy
  have hin : A'.map f ≤ C ⊓ A.map f := le_inf hC (Submodule.map_mono hsub)
  have hI := Submodule.finrank_mono hin
  have hU := C.finrank_sup_add_finrank_inf_eq (A.map f)
  rw [map_dim_inj hi A'] at hI
  rw [map_dim_inj hi A] at hU
  change 2 * finrank k ↥(C ⊔ A.map f) ≤ _
  omega

variable [CharP E 2] [DecidableEq E]

private lemma rect_ordered_false (A B : Submodule k E) (D : Finset E)
    (τ : E →ₗ[k] k) (ht : τ ≠ 0) {h d r l : ℕ}
    (hn : Odd (finrank k E)) (hn' : 100 ≤ finrank k E)
    (hr : 147 * finrank k E ≤ 100 * r) (hr' : 2 * r ≤ 3 * finrank k E)
    (ha : h ≤ finrank k A) (hab : finrank k A ≤ finrank k B)
    (hs : h + finrank k A + finrank k B = r) (hd : d ≤ h)
    (hc : 2 ^ d ≤ D.card) (h0 : ∀ z ∈ D, z ≠ 0)
    (hl : 2 * r ≤ 2 * finrank k E + 2 * h + l)
    (hg : 4 * (l+h) + 4 * finrank k E + 8 < 3 * r + 4 * d)
    (hp : ∀ z ∈ D, ∃ A' : Submodule k E, A' ≤ A ∧ 2 * finrank k A ≤ l + 2 * finrank k A' ∧
      ∀ x ∈ A', ∀ y ∈ B, τ (z*x*y) = 0) : False := by
  obtain ⟨μ, hμ⟩ := card_pos.mp ((pow_pos (by decide : 0 < 2) d).trans_le hc)
  have hμ0 := h0 μ hμ
  let S := insert 0 (D.image (· / μ))
  let C := (rectPair τ μ).orthogonal B
  have hC : finrank k B + finrank k C = finrank k E := rectPair_dim τ ht hμ0 B
  have hzero : 0 ∈ S := mem_insert_self _ _
  have hone : 1 ∈ S :=
    mem_insert_of_mem (mem_image.mpr ⟨μ, hμ, div_self hμ0⟩)
  have hsize : 2 ^ d ≤ S.card := by
    apply le_trans _ (card_le_card (subset_insert 0 (D.image (· / μ))))
    rw [card_image_of_injective _ (fun _ _ he ↦ (div_left_inj₀ hμ0).mp he)]
    exact hc
  have hlarge : 147 * finrank k E < 400 * d := by omega
  have hd' : finrank k E < 3 * d := by omega
  have hbound : ∀ s ∈ S, 2 * finrank k ↥(C ⊔ A.map (LinearMap.mul k E s)) ≤
      2 * finrank k C + l := by
    intro s hs'
    rcases mem_insert.mp hs' with rfl | hz
    · rw [map_zero, Submodule.map_zero, sup_bot_eq]
      omega
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hz
    exact rect_normalize A B τ hμ0 (h0 z hz') (hp z hz')
  have hcases := ratio_set_cases A C S hn hzero hone hsize hd' hbound
  omega

/-- A family of large rectangular kernels contradicts the exponent
inequality from the weighted rank bucket, in either ordering of A and B. -/
theorem rectangle_false (A B : Submodule k E) (D : Finset E)
    (τ : E →ₗ[k] k) (ht : τ ≠ 0) {h d r l : ℕ}
    (hn : Odd (finrank k E)) (hn' : 100 ≤ finrank k E)
    (hr : 147 * finrank k E ≤ 100 * r) (hr' : 2 * r ≤ 3 * finrank k E)
    (ha : h ≤ finrank k A) (hb : h ≤ finrank k B)
    (hs : h + finrank k A + finrank k B = r) (hd : d ≤ h)
    (hc : 2 ^ d ≤ D.card) (h0 : ∀ z ∈ D, z ≠ 0)
    (hl : 2 * r ≤ 2 * finrank k E + 2 * h + l)
    (hg : 4 * (l+h) + 4 * finrank k E + 8 < 3 * r + 4 * d)
    (hp : ∀ z ∈ D, ∃ A' : Submodule k E, A' ≤ A ∧ 2 * finrank k A ≤ l + 2 * finrank k A' ∧
      ∀ x ∈ A', ∀ y ∈ B, τ (z*x*y) = 0) : False := by
  rcases le_total (finrank k A) (finrank k B) with hab | hba
  · exact rect_ordered_false A B D τ ht hn hn' hr hr' ha hab hs hd hc h0 hl hg hp
  exact rect_ordered_false B A D τ ht hn hn' hr hr' hb hba (by omega) hd hc h0 hl hg
    (fun z hz ↦ rect_flip A B τ ht (h0 z hz) (hp z hz))

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.rectangle_dim_le
#print axioms ExplicitRIP.Cubic.rectangle_false
