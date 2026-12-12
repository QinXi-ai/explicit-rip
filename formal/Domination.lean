import WalshEnergy

/-!
# Domination by the projected Walsh rectangle

Group the selected labels at each physical point. Orthonormal synthesis
preserves the input energy, the scalar Walsh bound applies coordinate by
coordinate, and Bessel's inequality contracts the output energy. The
bilinear form uses the convention that the first slot is conjugate-linear.
-/

open Finset Real
open scoped ComplexConjugate

namespace ExplicitRIP.Walsh
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
variable (Q : G →ₗ[ZMod 2] G →ₗ[ZMod 2] ZMod 2)
variable [Fintype G] [DecidableEq G]

/-- The scalar restriction estimate, with the input and output sums
unnormalized. No nondegeneracy of the bilinear form is needed. -/
lemma mass_le_opNorm (E Y : Finset G) (c : G → ℂ) :
    mass Q E Y c ≤ ‖restricted Q E Y‖^2 * (Fintype.card G : ℝ) *
      ∑ x ∈ E, ‖c x‖^2 := by
  let w : EuclideanSpace ℂ E := WithLp.toLp 2 (fun x : E ↦ c x)
  have hw : ‖w‖^2 = ∑ x ∈ E, ‖c x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, ← sum_coe_sort E]
  rw [mass_eq_norm_sq Q E Y w c (fun _ ↦ rfl), ← hw, mul_comm _ (Fintype.card G : ℝ),
    mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((restricted Q E Y).le_opNorm w) 2) (Nat.cast_nonneg _)

private lemma norm_restricted_mono_right (E : Finset G) {Y Y' : Finset G} (hY : Y ⊆ Y') :
    ‖restricted Q E Y‖ ≤ ‖restricted Q E Y'‖ := by
  obtain ⟨z, hz, hmax⟩ := norm_witness Q E Y
  have hG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply le_of_mul_le_mul_left _ hG
  rw [← hmax, mul_comm]
  calc
    _ ≤ mass Q E Y' z := sum_le_sum_of_subset_of_nonneg hY (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := (mass_le_opNorm Q E Y' z).trans (mul_le_of_le_one_right (by positivity) hz)

/-- Enlarging either support cannot decrease the restricted Walsh norm. -/
theorem norm_restricted_mono {E E' Y Y' : Finset G} (hE : E ⊆ E') (hY : Y ⊆ Y') :
    ‖restricted Q E Y‖ ≤ ‖restricted Q E' Y'‖ := by
  apply (norm_restricted_mono_right Q E hY).trans
  rw [← norm_restricted_flip Q E Y', ← norm_restricted_flip Q E' Y']
  exact norm_restricted_mono_right Q.flip Y' hE

variable {ι κ : Type*} [Fintype κ]

/-- The same operator bound holds after tensoring with a finite-dimensional
identity. The factor is independent of the number of coordinates. -/
theorem vector_mass_le_opNorm (E Y : Finset G) (v : G → EuclideanSpace ℂ κ) :
    ∑ y ∈ Y, ‖∑ x ∈ E, χ Q x y • v x‖^2 ≤
      ‖restricted Q E Y‖^2 * (Fintype.card G : ℝ) * ∑ x ∈ E, ‖v x‖^2 := by
  have hcoord (y : G) (j : κ) :
      (∑ x ∈ E, χ Q x y • v x) j = transform Q E (fun x ↦ v x j) y := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      transform, mul_comm]
  simp only [EuclideanSpace.norm_sq_eq, hcoord]
  rw [sum_comm, sum_comm (s := E), mul_sum]
  exact sum_le_sum fun j _ ↦ mass_le_opNorm Q E Y (fun x ↦ v x j)

section Fibers

variable {X : Type*} [DecidableEq X] [DecidableEq ι]

private def labelsAt (A : Finset (X × ι)) (x : X) : Finset ι :=
  (A.filter (fun p ↦ p.1 = x)).image Prod.snd

private lemma sum_by_point {M : Type*} [AddCommMonoid M] (A : Finset (X × ι)) (f : X × ι → M) :
    ∑ x ∈ A.image Prod.fst, ∑ i ∈ labelsAt A x, f (x, i) = ∑ p ∈ A, f p := by
  rw [← sum_fiberwise_of_maps_to (s := A) (t := A.image Prod.fst)
    (fun p hp ↦ mem_image_of_mem Prod.fst hp) f]
  refine sum_congr rfl fun x _ ↦ ?_
  unfold labelsAt
  rw [sum_image]
  · exact sum_congr rfl fun p hp ↦ by rw [← (mem_filter.mp hp).2]
  · intro p hp r hr he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) he

end Fibers

private lemma synthesis_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {v : ι → V} (hv : Orthonormal ℂ v) (S : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ S, conj (c i) • v i‖^2 = ∑ i ∈ S, ‖c i‖^2 := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_sum, Complex.ofReal_pow, starRingEnd_self_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] using hv.inner_sum (fun i ↦ conj (c i)) (fun i ↦ conj (c i)) S

/-- Energy domination for arbitrary complex input coefficients. At a
physical point the adjoint of the output synthesis map is a contraction,
even if only some labels occur in the output support. -/
theorem modulated_mass_le (u : G → ι → EuclideanSpace ℂ κ)
    (hu : ∀ x, Orthonormal ℂ (u x)) (A B : Finset (G × ι)) (c : G × ι → ℂ) :
    ∑ r ∈ B, ‖∑ p ∈ A, c p * (χ Q p.1 r.1 * inner ℂ (u p.1 p.2) (u r.1 r.2))‖^2 ≤
      ‖restricted Q (A.image Prod.fst) (B.image Prod.fst)‖^2 * (Fintype.card G : ℝ) *
        ∑ p ∈ A, ‖c p‖^2 := by
  classical
  let v (x : G) := ∑ i ∈ labelsAt A x, conj (c (x, i)) • u x i
  let w (y : G) := ∑ x ∈ A.image Prod.fst, χ Q x y • v x
  have hv : ∑ x ∈ A.image Prod.fst, ‖v x‖^2 = ∑ p ∈ A, ‖c p‖^2 := by
    rw [← sum_by_point A (fun p ↦ ‖c p‖^2)]
    exact sum_congr rfl fun x _ ↦ synthesis_norm_sq (hu x) (labelsAt A x) (fun i ↦ c (x, i))
  have hw (r : G × ι) :
      ∑ p ∈ A, c p * (χ Q p.1 r.1 * inner ℂ (u p.1 p.2) (u r.1 r.2)) =
        inner ℂ (w r.1) (u r.1 r.2) := by
    rw [← sum_by_point A (fun p ↦ c p * (χ Q p.1 r.1 * inner ℂ (u p.1 p.2) (u r.1 r.2)))]
    simp only [w, v, sum_inner, inner_smul_left, conj_χ, mul_sum, starRingEnd_self_apply]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  simp only [hw]
  rw [← hv, ← sum_by_point B (fun r ↦ ‖inner ℂ (w r.1) (u r.1 r.2)‖^2)]
  apply le_trans _ (vector_mass_le_opNorm Q (A.image Prod.fst) (B.image Prod.fst) v)
  refine sum_le_sum fun y _ ↦ ?_
  simpa only [norm_inner_symm (w y)] using
    (hu y).sum_inner_products_le (w y) (s := labelsAt B y)

/-- Bilinear domination for coefficients in the closed unit disk.
Only the selected entries need satisfy the coefficient bounds. -/
theorem flat_domination_of_le_one (u : G → ι → EuclideanSpace ℂ κ)
    (hu : ∀ x, Orthonormal ℂ (u x)) (A B : Finset (G × ι))
    (c d : G × ι → ℂ) (hc : ∀ p ∈ A, ‖c p‖ ≤ 1) (hd : ∀ r ∈ B, ‖d r‖ ≤ 1) :
    ‖∑ r ∈ B, d r * ∑ p ∈ A, c p * (χ Q p.1 r.1 * inner ℂ (u p.1 p.2) (u r.1 r.2))‖^2 ≤
      ‖restricted Q (A.image Prod.fst) (B.image Prod.fst)‖^2 * (Fintype.card G : ℝ) *
        A.card * B.card := by
  have bound (S : Finset (G × ι)) (a : G × ι → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1) :
      ∑ p ∈ S, ‖a p‖^2 ≤ (S.card : ℝ) := by
    simpa using sum_le_card_nsmul S (fun p ↦ ‖a p‖^2) 1
      (fun p hp ↦ pow_le_one₀ (norm_nonneg _) (ha p hp))
  apply (cauchy B d (fun r ↦ ∑ p ∈ A,
    c p * (χ Q p.1 r.1 * inner ℂ (u p.1 p.2) (u r.1 r.2)))).trans
  rw [mul_comm]
  refine mul_le_mul ((modulated_mass_le Q u hu A B c).trans ?_) (bound B d hd)
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (bound A c hc) (by positivity)

/-- Flat bilinear domination. The restricted norm only depends on the
physical projections, while both cardinality factors count all labels. -/
theorem flat_domination (u : G → ι → EuclideanSpace ℂ κ)
    (hu : ∀ x, Orthonormal ℂ (u x)) (A B : Finset (G × ι))
    (c d : G × ι → ℂ) (hc : ∀ p, ‖c p‖ = 1) (hd : ∀ r, ‖d r‖ = 1) :
    ‖∑ r ∈ B, d r * ∑ p ∈ A, c p * (χ Q p.1 r.1 * inner ℂ (u p.1 p.2) (u r.1 r.2))‖^2 ≤
      ‖restricted Q (A.image Prod.fst) (B.image Prod.fst)‖^2 * (Fintype.card G : ℝ) *
        A.card * B.card :=
  flat_domination_of_le_one Q u hu A B c d (fun p _ ↦ (hc p).le) (fun r _ ↦ (hd r).le)

variable [DecidableEq ι]

/-- The modulated rectangle with the same normalization and orientation
as `restricted`. Its columns are indexed by A and its rows by B. -/
def modulatedRestricted (u : G → ι → EuclideanSpace ℂ κ) (A B : Finset (G × ι)) :
    EuclideanSpace ℂ A →L[ℂ] EuclideanSpace ℂ B :=
  ((√(Fintype.card G : ℝ) : ℝ) : ℂ)⁻¹ •
    (Matrix.toEuclideanLin (Matrix.of fun (r : B) (p : A) ↦
      χ Q p.val.1 r.val.1 * inner ℂ (u p.val.1 p.val.2) (u r.val.1 r.val.2))).toContinuousLinearMap

/-- Pointwise isometries give domination of the normalized operator
norm by the Walsh norm on the two projected supports. -/
theorem norm_modulatedRestricted_le (u : G → ι → EuclideanSpace ℂ κ)
    (hu : ∀ x, Orthonormal ℂ (u x)) (A B : Finset (G × ι)) :
    ‖modulatedRestricted Q u A B‖ ≤ ‖restricted Q (A.image Prod.fst) (B.image Prod.fst)‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro w hw
  let c (p : G × ι) := if hp : p ∈ A then w ⟨p, hp⟩ else 0
  have hc (p : A) : c p = w p := by simp [c, p.property]
  have hunit : ∑ p ∈ A, ‖c p‖^2 = 1 := by
    rw [← sum_coe_sort A]
    simp only [hc, ← EuclideanSpace.norm_sq_eq, hw, one_pow]
  have h := modulated_mass_le Q u hu A B c
  rw [hunit, mul_one, mul_comm] at h
  have hn : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply le_of_mul_le_mul_left _ hn
  apply le_trans _ h
  rw [modulatedRestricted, smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, inv_pow, sq_sqrt hn.le,
    ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, EuclideanSpace.norm_sq_eq, ← sum_coe_sort B]
  apply le_of_eq
  refine sum_congr rfl fun r _ ↦ ?_
  congr 2
  change (∑ p : A, (χ Q p.val.1 r.val.1 *
    inner ℂ (u p.val.1 p.val.2) (u r.val.1 r.val.2)) * w p) = _
  rw [← sum_coe_sort A]
  exact sum_congr rfl fun p _ ↦ by rw [hc, mul_comm]

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.norm_restricted_mono
#print axioms ExplicitRIP.Walsh.vector_mass_le_opNorm
#print axioms ExplicitRIP.Walsh.modulated_mass_le
#print axioms ExplicitRIP.Walsh.flat_domination_of_le_one
#print axioms ExplicitRIP.Walsh.flat_domination
#print axioms ExplicitRIP.Walsh.norm_modulatedRestricted_le
