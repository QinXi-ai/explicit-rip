import AffineSlice

/-!
# Walsh inversion from one large restricted image

The finite sums in `transform` and `mass` are unnormalized. The operator
`restricted` uses the factor 1 / √|G|. The main theorem `inverse_of_opNorm`
starts from its norm and ends with a single affine witness. The bilinear
form only needs to separate points on the input side.
-/

open Finset Real
open scoped ComplexConjugate Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
variable (Q : G →ₗ[ZMod 2] G →ₗ[ZMod 2] ZMod 2)

/-- The binary character (-1) ^ Q(x,y), realized in the complex numbers. -/
def χ (x y : G) : ℂ := if Q x y = 0 then 1 else -1

@[simp] lemma norm_χ (x y : G) : ‖χ Q x y‖ = 1 := by
  unfold χ
  split <;> simp

@[simp] lemma conj_χ (x y : G) : conj (χ Q x y) = χ Q x y := by
  unfold χ
  split <;> simp

private lemma sign_add (a b : ZMod 2) :
    (if a + b = 0 then (1 : ℂ) else -1) =
    (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have h : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u + v = 0 := by decide
  simp [ha, hb, h a b ha hb]

lemma χ_add_left (x z y : G) : χ Q (x + z) y = χ Q x y * χ Q z y := by
  simp only [χ, map_add, LinearMap.add_apply, sign_add]

lemma χ_add_right (x y z : G) : χ Q x (y + z) = χ Q x y * χ Q x z := by
  simp only [χ, map_add, sign_add]

/-- The transform of coefficients restricted to A. -/
def transform (A : Finset G) (c : G → ℂ) (y : G) : ℂ :=
  ∑ x ∈ A, c x * χ Q x y

/-- Squared mass on the output set Y. -/
def mass (A Y : Finset G) (c : G → ℂ) : ℝ :=
  ∑ y ∈ Y, ‖transform Q A c y‖ ^ 2

lemma mass_nonneg (A Y : Finset G) (c : G → ℂ) : 0 ≤ mass Q A Y c :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

lemma transform_sq (A : Finset G) (c : G → ℂ) (y : G) :
    (transform Q A c y)^2 =
    ∑ p ∈ A ×ˢ A, (c p.1 * c p.2) * χ Q (p.1 + p.2) y := by
  rw [transform, sq, sum_mul_sum, sum_product]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun z _ ↦ ?_
  dsimp
  rw [χ_add_left]
  ring

variable [Fintype G]

lemma sum_χ_zero (hQ : Q.SeparatingLeft) {x : G} (hx : x ≠ 0) :
    ∑ y, χ Q x y = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, Q x z ≠ 0 := by
    by_contra! h
    exact hx (hQ x h)
  have hn : χ Q x z = -1 := ite_eq_right hz
  have ht := Equiv.sum_comp (Equiv.addRight z) (χ Q x)
  change ∑ y, χ Q x (y + z) = ∑ y, χ Q x y at ht
  simp only [χ_add_right, hn, mul_neg_one, sum_neg_distrib] at ht
  apply (mul_eq_zero.mp (show (2 : ℂ) * ∑ y, χ Q x y = 0 from by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp ht.symm)).resolve_left
  norm_num

variable [DecidableEq G]

lemma orthogonality (hQ : Q.SeparatingLeft) (x z : G) :
    ∑ y, χ Q x y * conj (χ Q z y) =
      if x = z then (Fintype.card G : ℂ) else 0 := by
  simp only [conj_χ, ← χ_add_left, ← ZModModule.sub_eq_add]
  by_cases h : x = z
  · simp [h, χ]
  rw [ite_eq_right h]
  exact sum_χ_zero Q hQ (sub_ne_zero.mpr h)

section Vector

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Vector-valued Plancherel on the full frequency space. No completeness
or finite-dimensional assumption on the coefficient space is needed. -/
lemma vector_plancherel (hQ : Q.SeparatingLeft) (P : Finset G) (u v : G → V) :
    ∑ y, inner ℂ (∑ x ∈ P, χ Q x y • u x) (∑ z ∈ P, χ Q z y • v z) =
      (Fintype.card G : ℂ) * ∑ x ∈ P, inner ℂ (u x) (v x) := by
  have h (x z : G) : ∑ y, χ Q x y * χ Q z y =
      if x = z then (Fintype.card G : ℂ) else 0 := by
    simpa only [conj_χ] using orthogonality Q hQ x z
  simp only [sum_inner]
  simp only [inner_sum]
  simp only [inner_smul_left, inner_smul_right]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, conj_χ, h]
  simp [ite_mul, hx]

/-- Parseval for the unnormalized Walsh transform of vector coefficients. -/
theorem vector_parseval (hQ : Q.SeparatingLeft) (P : Finset G) (u : G → V) :
    ∑ y, ‖∑ x ∈ P, χ Q x y • u x‖^2 =
      (Fintype.card G : ℝ) * ∑ x ∈ P, ‖u x‖^2 := by
  apply Complex.ofReal_injective
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
    using vector_plancherel Q hQ P u u

/-- With unit inputs the total mass counts the points of P. -/
lemma vector_parseval_of_unit (hQ : Q.SeparatingLeft) (P : Finset G) (u : G → V)
    (hu : ∀ x ∈ P, ‖u x‖ = 1) :
    ∑ y, ‖∑ x ∈ P, χ Q x y • u x‖^2 = (Fintype.card G : ℝ) * P.card := by
  rw [vector_parseval Q hQ]
  congr 1
  simpa using sum_congr (s₁ := P) (s₂ := P) rfl
    (f := fun x ↦ ‖u x‖^2) (g := fun _ ↦ (1 : ℝ)) (fun x hx ↦ by simp [hu x hx])

end Vector

private lemma norm_fourth (u : ℂ) :
    ((‖u‖ ^ 4 : ℝ) : ℂ) = u^2 * conj (u^2) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul]

/-- Only equal pair sums survive. The weights may be arbitrary complex
numbers of modulus at most one. -/
theorem fourth_moment (hQ : Q.SeparatingLeft) (A : Finset G) (c : G → ℂ)
    (hc : ∀ x ∈ A, ‖c x‖ ≤ 1) :
    ∑ y, ‖transform Q A c y‖ ^ 4 ≤
      (Fintype.card G : ℝ) * (A.addEnergy A : ℝ) := by
  let P := A ×ˢ A
  let w (p : G × G) := c p.1 * c p.2
  let s (p : G × G) := p.1 + p.2
  have hw (p : G × G) (hp : p ∈ P) : ‖w p‖ ≤ 1 := by
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    rw [show w p = c p.1 * c p.2 from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc _ hu)).trans (hc _ hv)
  have h4 (y : G) : ((‖transform Q A c y‖ ^ 4 : ℝ) : ℂ) =
      ∑ t ∈ P ×ˢ P, (w t.1 * conj (w t.2)) *
        (χ Q (s t.1) y * conj (χ Q (s t.2) y)) := by
    rw [sum_product P P, norm_fourth, transform_sq, map_sum, sum_mul_sum]
    refine sum_congr rfl fun p _ ↦ sum_congr rfl fun r _ ↦ ?_
    dsimp [s, w]
    rw [map_mul]
    ring
  have hn : 0 ≤ ∑ y, ‖transform Q A c y‖ ^ 4 := sum_nonneg fun _ _ ↦ by positivity
  calc
    _ = ‖((∑ y, ‖transform Q A c y‖ ^ 4 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hn]
    _ = ‖∑ t ∈ P ×ˢ P, (w t.1 * conj (w t.2)) *
        (if s t.1 = s t.2 then (Fintype.card G : ℂ) else 0)‖ := by
      simp only [Complex.ofReal_sum, h4]
      rw [sum_comm]
      simp only [← mul_sum, orthogonality Q hQ]
    _ ≤ ∑ t ∈ P ×ˢ P, ‖(w t.1 * conj (w t.2)) *
        (if s t.1 = s t.2 then (Fintype.card G : ℂ) else 0)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ P ×ˢ P, if s t.1 = s t.2 then (Fintype.card G : ℝ) else 0 := by
      refine sum_le_sum fun t ht ↦ ?_
      obtain ⟨hp, hr⟩ := mem_product.mp ht
      split
      · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
        exact mul_le_of_le_one_left (by positivity)
          ((mul_le_of_le_one_left (norm_nonneg _) (hw _ hp)).trans (hw _ hr))
      · simp
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, addEnergy_eq_card_filter]

/-- Cauchy--Schwarz on Y followed by the unrestricted fourth moment. -/
theorem mass_sq_le (hQ : Q.SeparatingLeft) (A Y : Finset G) (c : G → ℂ)
    (hc : ∀ x ∈ A, ‖c x‖ ≤ 1) :
    mass Q A Y c ^ 2 ≤
      (Y.card : ℝ) * ((Fintype.card G : ℝ) * (A.addEnergy A : ℝ)) := by
  have h := sum_mul_sq_le_sq_mul_sq Y (fun _ ↦ (1 : ℝ))
    (fun y ↦ ‖transform Q A c y‖^2)
  have hY : ∑ y ∈ Y, ‖transform Q A c y‖^4 ≤ ∑ y, ‖transform Q A c y‖^4 :=
    sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (hY.trans (fourth_moment Q hQ A c hc)) (Nat.cast_nonneg Y.card))
  simpa [mass, ← pow_mul] using h

omit [Fintype G] [DecidableEq G] in
lemma mass_le (A Y : Finset G) (c : G → ℂ) (hc : ∀ x ∈ A, ‖c x‖ ≤ 1) :
    mass Q A Y c ≤ (Y.card : ℝ) * (A.card : ℝ)^2 := by
  rw [← nsmul_eq_mul, mass]
  refine sum_le_card_nsmul _ _ _ fun y _ ↦ ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le A _).trans
  simpa using sum_le_card_nsmul A (fun x ↦ ‖c x * χ Q x y‖) 1
    (fun x hx ↦ by simpa using hc x hx)

/-- A flat input with squared normalized gain δ forces both a large
rectangle and large additive energy, keeping the actual cardinalities. -/
theorem flat_energy (hQ : Q.SeparatingLeft) (A Y : Finset G) (hA : A.Nonempty)
    (c : G → ℂ) (hc : ∀ x ∈ A, ‖c x‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : (Fintype.card G : ℝ) * δ * A.card ≤ mass Q A Y c) :
    (Fintype.card G : ℝ) * δ ≤ (A.card : ℝ) * Y.card ∧
    (Fintype.card G : ℝ) * δ^2 * (A.card : ℝ)^2 ≤ (Y.card : ℝ) * (A.addEnergy A : ℝ) := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hN : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply le_of_mul_le_mul_right _ ha
    exact hlarge.trans ((mass_le Q A Y c hc).trans_eq (by ring))
  · apply le_of_mul_le_mul_left _ hN
    calc
      _ = ((Fintype.card G : ℝ) * δ * A.card)^2 := by ring
      _ ≤ mass Q A Y c ^ 2 := pow_le_pow_left₀ (by positivity) hlarge _
      _ ≤ _ := (mass_sq_le Q hQ A Y c hc).trans_eq (by ring)

omit [Module (ZMod 2) G] in
/-- Convert the energy estimate into the parameter used by the affine
slice theorem. The area hypothesis can refer to any ambient rectangle. -/
theorem energy_of_area {A Y : Finset G} {δ K : ℝ} (hδ : 0 < δ)
    (hen : (Fintype.card G : ℝ) * δ^2 * (A.card : ℝ)^2 ≤
      (Y.card : ℝ) * (A.addEnergy A : ℝ))
    (harea : (A.card : ℝ) * Y.card ≤ (Fintype.card G : ℝ) * δ^2 * K) :
    (A.card : ℝ)^3 ≤ K * (A.addEnergy A : ℝ) := by
  have hN : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (mul_pos hN (pow_pos hδ 2))
  calc
    _ = (A.card : ℝ) * ((Fintype.card G : ℝ) * δ^2 * (A.card : ℝ)^2) := by ring
    _ ≤ (A.card : ℝ) * ((Y.card : ℝ) * (A.addEnergy A : ℝ)) :=
      mul_le_mul_of_nonneg_left hen (Nat.cast_nonneg _)
    _ = ((A.card : ℝ) * Y.card) * (A.addEnergy A : ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right harea (Nat.cast_nonneg _)).trans_eq (by ring)

section Layer

variable {ι : Type*}

private lemma loss_pos (E : Finset ι) : 0 < 1 + log E.card := by
  by_cases h : E.Nonempty
  · exact add_pos_of_pos_of_nonneg one_pos (log_nonneg (by exact_mod_cast h.card_pos))
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- A discrete dual form of the one-sided layer-cake estimate. Repeatedly
discard a smallest coordinate. Unless the current set already works, this
costs less than R / n at size n. Summing costs gives the logarithmic loss. -/
theorem layer (E : Finset ι) (a : ι → ℝ) (ha : ∀ x, 0 ≤ a x) (R : ℝ)
    (hR : 0 ≤ R) (hE : E.Nonempty)
    (hmass : (1 + log E.card) * R ≤ ∑ x ∈ E, a x ^ 2) :
    ∃ A ⊆ E, A.Nonempty ∧ (A.card : ℝ) * R ≤ (∑ x ∈ A, a x)^2 := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : (E.card : ℝ) * R ≤ (∑ x ∈ E, a x)^2
    · exact ⟨E, Subset.refl _, hE, h⟩
    obtain ⟨x, hx, hmin⟩ := E.exists_min_image a hE
    have hn : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
    have hmin' : (E.card : ℝ) * a x ≤ ∑ y ∈ E, a y := by
      simpa using sum_le_sum (s := E) (f := fun _ ↦ a x) (g := a) hmin
    have hsmall : a x ^ 2 * E.card < R := by
      apply lt_of_mul_lt_mul_left _ hn.le
      calc
        _ = ((E.card : ℝ) * a x)^2 := by ring
        _ ≤ (∑ y ∈ E, a y)^2 := pow_le_pow_left₀ (mul_nonneg hn.le (ha x)) hmin' 2
        _ < _ := lt_of_not_ge h
    have hc := card_erase_add_one hx
    rw [← add_sum_erase E _ hx] at hmass
    by_cases hB : (E.erase x).Nonempty
    · have hb : 0 < ((E.erase x).card : ℝ) := by exact_mod_cast hB.card_pos
      have hlog : (E.card : ℝ)⁻¹ ≤ log E.card - log (E.erase x).card := by
        rw [← log_div hn.ne' hb.ne']
        refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos hn hb))
        rw [inv_div]
        have hc' : ((E.erase x).card : ℝ) + 1 = E.card := by exact_mod_cast hc
        field_simp
        linarith only [hc']
      have hs := (lt_div_iff₀ hn).mpr hsmall
      rw [div_eq_mul_inv] at hs
      have hs' := hs.trans_le (mul_le_mul_of_nonneg_left hlog hR)
      have hmass' : (1 + log (E.erase x).card) * R ≤ ∑ y ∈ E.erase x, a y ^ 2 := by
        linarith only [hs', hmass]
      obtain ⟨A, hAE, hA, hgain⟩ := ih (E.erase x) (erase_ssubset hx) hB hmass'
      exact ⟨A, hAE.trans (erase_subset _ _), hA, hgain⟩
    · rw [not_nonempty_iff_eq_empty] at hB
      rw [hB] at hc hmass
      rw [← hc] at hmass hsmall
      simp at hmass hsmall
      exact (hsmall.not_ge hmass).elim

/-- A unit phase even when the corresponding coordinate is zero. -/
def phase (u : ℂ) : ℂ := if u = 0 then 1 else conj u / (‖u‖ : ℂ)

@[simp] lemma norm_phase (u : ℂ) : ‖phase u‖ = 1 := by
  by_cases hu : u = 0
  · simp [hu, phase]
  simp [phase, hu, Complex.norm_real]

lemma phase_mul (u : ℂ) : phase u * u = (‖u‖ : ℂ) := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hu
  rw [phase, ite_eq_right hu, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  field_simp

lemma cauchy (S : Finset ι) (z w : ι → ℂ) :
    ‖∑ x ∈ S, z x * w x‖^2 ≤
      (∑ x ∈ S, ‖z x‖^2) * ∑ x ∈ S, ‖w x‖^2 := by
  apply le_trans _ (sum_mul_sq_le_sq_mul_sq S (fun x ↦ ‖z x‖) (fun x ↦ ‖w x‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul] using norm_sum_le S (fun x ↦ z x * w x)

/-- One-sided flattening for any finite complex matrix. Test against the
original image and apply the discrete layer estimate to the dual vector. -/
theorem flat_of_unit {κ : Type*} (M : ι → κ → ℂ) (E : Finset ι) (Y : Finset κ)
    (z : ι → ℂ) (hz : ∑ x ∈ E, ‖z x‖^2 ≤ 1) (R : ℝ) (hR : 0 < R)
    (hlarge : (1 + log E.card) * R ≤ ∑ y ∈ Y, ‖∑ x ∈ E, z x * M x y‖^2) :
    ∃ A ⊆ E, A.Nonempty ∧ ∃ c : ι → ℂ, (∀ x, ‖c x‖ = 1) ∧
      R * A.card ≤ ∑ y ∈ Y, ‖∑ x ∈ A, c x * M x y‖^2 := by
  let f (y : κ) := ∑ x ∈ E, z x * M x y
  let m := ∑ y ∈ Y, ‖f y‖^2
  let d (x : ι) := ∑ y ∈ Y, M x y * conj (f y)
  have hE : E.Nonempty := by
    by_contra! h
    simp [h] at hlarge
    exact hR.not_ge hlarge
  have hm : 0 < m := (mul_pos (loss_pos E) hR).trans_le hlarge
  have pair (A : Finset ι) (c : ι → ℂ) :
      ∑ x ∈ A, c x * d x = ∑ y ∈ Y, (∑ x ∈ A, c x * M x y) * conj (f y) := by
    simp only [d, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have hself : ∑ x ∈ E, z x * d x = (m : ℂ) := by
    rw [pair]
    simp only [m, f, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
  have hd : m^2 ≤ ∑ x ∈ E, ‖d x‖^2 := by
    have h := cauchy E z d
    rw [hself, Complex.norm_real, Real.norm_of_nonneg hm.le] at h
    exact h.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _) hz)
  have htest : (1 + log E.card) * (R * m) ≤ ∑ x ∈ E, ‖d x‖^2 := by
    rw [← mul_assoc]
    rw [sq] at hd
    exact (mul_le_mul_of_nonneg_right hlarge hm.le).trans hd
  obtain ⟨A, hAE, hA, hgain⟩ := layer E (fun x ↦ ‖d x‖) (fun _ ↦ norm_nonneg _)
    (R * m) (mul_pos hR hm).le hE htest
  let c (x : ι) := phase (d x)
  refine ⟨A, hAE, hA, c, fun _ ↦ norm_phase _, ?_⟩
  have hphase : ‖∑ x ∈ A, c x * d x‖ = ∑ x ∈ A, ‖d x‖ := by
    simp only [c, phase_mul, ← Complex.ofReal_sum, Complex.norm_real]
    exact Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
  apply le_of_mul_le_mul_right _ hm
  calc
    _ = (A.card : ℝ) * (R * m) := by ring
    _ ≤ (∑ x ∈ A, ‖d x‖)^2 := hgain
    _ = ‖∑ y ∈ Y, (∑ x ∈ A, c x * M x y) * conj (f y)‖^2 := by rw [← pair, hphase]
    _ ≤ _ := by
      simpa only [m, Complex.norm_conj] using
        cauchy Y (fun y ↦ ∑ x ∈ A, c x * M x y) (fun y ↦ conj (f y))

/-- The dual layer estimate in upper-bound form. Its hypotheses only
test nonempty subsets and coefficients of modulus exactly one. -/
lemma sum_sq_of_flat (E : Finset ι) (b : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hflat : ∀ A ⊆ E, A.Nonempty → ∀ c : ι → ℂ, (∀ x, ‖c x‖ = 1) →
      ‖∑ x ∈ A, c x * b x‖^2 ≤ C * A.card) :
    ∑ x ∈ E, ‖b x‖^2 ≤ (1 + log E.card) * C := by
  let m := ∑ x ∈ E, ‖b x‖^2
  have hl := loss_pos E
  by_cases hE : E.Nonempty
  · have hm : 0 ≤ m := sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨A, hAE, hA, hgain⟩ := layer E (fun x ↦ ‖b x‖) (fun _ ↦ norm_nonneg _)
      (m / (1 + log E.card)) (div_nonneg hm hl.le) hE
      (le_of_eq (mul_div_cancel₀ m hl.ne'))
    have htest := hflat A hAE hA (fun x ↦ phase (b x)) (fun _ ↦ norm_phase _)
    simp only [phase_mul, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)] at htest
    rw [mul_comm C] at htest
    have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    rw [mul_comm, ← div_le_iff₀ hl]
    exact le_of_mul_le_mul_left (hgain.trans htest) ha
  · simpa [not_nonempty_iff_eq_empty.mp hE] using hC

/-- The finite two-sided layer argument. Flat bilinear estimates on all
subrectangles bound the squared output norm for every unit-ball input. -/
theorem two_sided_layer {κ : Type*} (M : ι → κ → ℂ) (E : Finset ι) (Y : Finset κ)
    (C : ℝ) (hC : 0 ≤ C)
    (hflat : ∀ A ⊆ E, A.Nonempty → ∀ B ⊆ Y, B.Nonempty →
      ∀ (c : ι → ℂ) (d : κ → ℂ), (∀ x, ‖c x‖ = 1) → (∀ y, ‖d y‖ = 1) →
      ‖∑ y ∈ B, d y * ∑ x ∈ A, c x * M x y‖^2 ≤ C * A.card * B.card)
    (z : ι → ℂ) (hz : ∑ x ∈ E, ‖z x‖^2 ≤ 1) :
    ∑ y ∈ Y, ‖∑ x ∈ E, z x * M x y‖^2 ≤ (1 + log E.card) * ((1 + log Y.card) * C) := by
  let m := ∑ y ∈ Y, ‖∑ x ∈ E, z x * M x y‖^2
  have hl := loss_pos E
  by_cases hm : 0 < m
  · obtain ⟨A, hAE, hA, c, hc, hgain⟩ := flat_of_unit M E Y z hz
      (m / (1 + log E.card)) (div_pos hm hl)
      (le_of_eq (mul_div_cancel₀ m hl.ne'))
    have htest := sum_sq_of_flat Y (fun y ↦ ∑ x ∈ A, c x * M x y) (C * A.card)
      (mul_nonneg hC (Nat.cast_nonneg _))
      (fun B hBY hB d hd ↦ hflat A hAE hA B hBY hB c d hc hd)
    rw [← mul_assoc] at htest
    have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    rw [mul_comm, ← div_le_iff₀ hl]
    exact le_of_mul_le_mul_right (hgain.trans htest) ha
  · exact (le_of_not_gt hm).trans (mul_nonneg hl.le (mul_nonneg (loss_pos Y).le hC))

end Layer

/-- One-sided inverse estimate before the entropic step. Here δ is the
squared gain after paying the explicit logarithmic flattening loss. -/
theorem inverse_energy (hQ : Q.SeparatingLeft) (E Y : Finset G)
    (z : G → ℂ) (hz : ∑ x ∈ E, ‖z x‖^2 ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : (1 + log E.card) * ((Fintype.card G : ℝ) * δ) ≤ mass Q E Y z) :
    ∃ A ⊆ E, A.Nonempty ∧
      (Fintype.card G : ℝ) * δ ≤ (A.card : ℝ) * Y.card ∧
      (Fintype.card G : ℝ) * δ^2 * (A.card : ℝ)^2 ≤
        (Y.card : ℝ) * (A.addEnergy A : ℝ) := by
  have hN : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨A, hAE, hA, c, hc, hflat⟩ :=
    flat_of_unit (χ Q) E Y z hz _ (mul_pos hN hδ) hlarge
  exact ⟨A, hAE, hA, flat_energy Q hQ A Y hA c (fun x _ ↦ (hc x).le) δ hδ hflat⟩

/-- One-sided Walsh inversion with a squared overlap. In particular,
if |E| |Y| ≤ N B, one may take K = B / δ², where N = |G|. -/
theorem inverse_slice (hQ : Q.SeparatingLeft) (E Y : Finset G)
    (z : G → ℂ) (hz : ∑ x ∈ E, ‖z x‖^2 ≤ 1) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K)
    (hlarge : (1 + log E.card) * ((Fintype.card G : ℝ) * δ) ≤ mass Q E Y z)
    (harea : (E.card : ℝ) * Y.card ≤ (Fintype.card G : ℝ) * δ^2 * K) :
    ∃ A ⊆ E, A.Nonempty ∧
      (Fintype.card G : ℝ) * δ ≤ (A.card : ℝ) * Y.card ∧
      (A.card : ℝ)^3 ≤ K * (A.addEnergy A : ℝ) ∧
      ∃ (H : Submodule (ZMod 2) G) (v : G),
        let L := (H : Set G).toFinite.toFinset
        (A.card : ℝ) * L.card ≤ K^23 * ((A ∩ (L + {v})).card : ℝ)^2 := by
  obtain ⟨A, hAE, hA, hsize, he⟩ := inverse_energy Q hQ E Y z hz δ hδ hlarge
  have ha : (A.card : ℝ) ≤ E.card := Nat.cast_le.mpr (card_le_card hAE)
  have hen := energy_of_area hδ he
    ((mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans harea)
  exact ⟨A, hAE, hA, hsize, hen, affine_slice_sq A hA K hK hen⟩

/-- The lower bound on |Y| times the squared overlap used when summing
over cosets of the annihilator. No independent density losses are paid. -/
lemma slice_product {N a b m n δ K : ℝ} (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hsize : N * δ ≤ a * b)
    (hoverlap : a * n ≤ K^23 * m^2) :
    N * δ * n ≤ b * m^2 * K^23 := by
  calc
    _ ≤ a * b * n := mul_le_mul_of_nonneg_right hsize hn
    _ = b * (a * n) := by ring
    _ ≤ b * (K^23 * m^2) := mul_le_mul_of_nonneg_left hoverlap hb
    _ = _ := by ring

/-- The same affine witness simultaneously satisfies the squared overlap
and its product with the area lower bound. -/
theorem inverse_slice_product (hQ : Q.SeparatingLeft) (E Y : Finset G)
    (z : G → ℂ) (hz : ∑ x ∈ E, ‖z x‖^2 ≤ 1) (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K)
    (hlarge : (1 + log E.card) * ((Fintype.card G : ℝ) * δ) ≤ mass Q E Y z)
    (harea : (E.card : ℝ) * Y.card ≤ (Fintype.card G : ℝ) * δ^2 * K) :
    ∃ A ⊆ E, A.Nonempty ∧
      (Fintype.card G : ℝ) * δ ≤ (A.card : ℝ) * Y.card ∧
      ∃ (H : Submodule (ZMod 2) G) (v : G),
        let L := (H : Set G).toFinite.toFinset
        let m : ℝ := (A ∩ (L + {v})).card
        (A.card : ℝ) * L.card ≤ K^23 * m^2 ∧
        (Fintype.card G : ℝ) * δ * L.card ≤ (Y.card : ℝ) * m^2 * K^23 := by
  obtain ⟨A, hAE, hA, hsize, _, H, v, hoverlap⟩ :=
    inverse_slice Q hQ E Y z hz δ K hδ hK hlarge harea
  exact ⟨A, hAE, hA, hsize, H, v, hoverlap,
    slice_product (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsize hoverlap⟩

/-- The normalized adjoint Walsh rectangle on Euclidean spaces, with rows
indexed by Y and columns by E. The entries before normalization are real. -/
def restricted (E Y : Finset G) : EuclideanSpace ℂ E →L[ℂ] EuclideanSpace ℂ Y :=
  ((√(Fintype.card G : ℝ) : ℝ) : ℂ)⁻¹ •
    (Matrix.toEuclideanLin (Matrix.of fun (y : Y) (x : E) ↦ χ Q x y)).toContinuousLinearMap

/-- The squared Euclidean norm of the normalized image is mass / |G|. -/
lemma mass_eq_norm_sq (E Y : Finset G) (w : EuclideanSpace ℂ E)
    (z : G → ℂ) (hz : ∀ x : E, z x = w x) :
    mass Q E Y z = (Fintype.card G : ℝ) * ‖restricted Q E Y w‖^2 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [restricted, smul_apply, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, inv_pow, sq_sqrt (Nat.cast_nonneg _),
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul, EuclideanSpace.norm_sq_eq, mass,
    ← sum_coe_sort Y]
  refine sum_congr rfl fun y _ ↦ ?_
  congr 2
  change ∑ x ∈ E, z x * χ Q x y = ∑ x : E, χ Q x y * w x
  rw [← sum_coe_sort E]
  exact sum_congr rfl fun x _ ↦ by rw [hz, mul_comm]

/-- Compactness gives an exact maximizer, including for a zero-dimensional
input space. This avoids any slack at the threshold. -/
lemma norm_attained {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ) :
    ∃ w, ‖w‖ ≤ 1 ∧ ‖T‖ = ‖T w‖ := by
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ ι) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) T.continuous.norm.continuousOn
  have hw' : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  refine ⟨w, hw', le_antisymm ?_ (T.unit_le_opNorm w hw')⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro u hu
  exact hmax (show u ∈ Metric.closedBall (0 : EuclideanSpace ℂ ι) 1 by
    simp [Metric.mem_closedBall, hu])

/-- The two-sided layer bound for the Euclidean operator norm of the
rectangle with rows Y, columns E and entries M(x,y). -/
theorem opNorm_of_flat {ι κ : Type*} [DecidableEq ι] (M : ι → κ → ℂ) (E : Finset ι) (Y : Finset κ)
    (C : ℝ) (hC : 0 ≤ C)
    (hflat : ∀ A ⊆ E, A.Nonempty → ∀ B ⊆ Y, B.Nonempty →
      ∀ (c : ι → ℂ) (d : κ → ℂ), (∀ x, ‖c x‖ = 1) → (∀ y, ‖d y‖ = 1) →
      ‖∑ y ∈ B, d y * ∑ x ∈ A, c x * M x y‖^2 ≤ C * A.card * B.card) :
    ‖(Matrix.toEuclideanLin (Matrix.of fun (y : Y) (x : E) ↦ M x y)).toContinuousLinearMap‖^2
      ≤ (1 + log E.card) * ((1 + log Y.card) * C) := by
  let T := (Matrix.toEuclideanLin (Matrix.of fun (y : Y) (x : E) ↦ M x y)).toContinuousLinearMap
  obtain ⟨w, hw, hmax⟩ := norm_attained T
  let z (x : ι) := if hx : x ∈ E then w ⟨x, hx⟩ else 0
  have hz (x : E) : z x = w x := by simp [z, x.property]
  have hunit : ∑ x ∈ E, ‖z x‖^2 ≤ 1 := by
    rw [← sum_coe_sort E]
    simp only [hz, ← EuclideanSpace.norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hw
  apply le_trans _ (two_sided_layer M E Y C hC hflat z hunit)
  change ‖T‖^2 ≤ _
  rw [hmax, EuclideanSpace.norm_sq_eq, ← sum_coe_sort Y]
  apply le_of_eq
  refine sum_congr rfl fun y _ ↦ ?_
  congr 2
  change (∑ x : E, M x y * w x) = ∑ x ∈ E, z x * M x y
  rw [← sum_coe_sort E]
  exact sum_congr rfl fun x _ ↦ by rw [hz, mul_comm]

lemma norm_witness (E Y : Finset G) :
    ∃ z : G → ℂ, (∑ x ∈ E, ‖z x‖^2) ≤ 1 ∧
      mass Q E Y z = (Fintype.card G : ℝ) * ‖restricted Q E Y‖^2 := by
  obtain ⟨w, hw, hmax⟩ := norm_attained (restricted Q E Y)
  let z (x : G) := if hx : x ∈ E then w ⟨x, hx⟩ else 0
  have hz (x : E) : z x = w x := by simp [z, x.property]
  refine ⟨z, ?_, ?_⟩
  · rw [← sum_coe_sort E]
    simp only [hz, ← EuclideanSpace.norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hw
  · rw [hmax, mass_eq_norm_sq Q E Y w z hz]

/-- Interchanging the two sides and transposing the bilinear form preserves
the operator norm. This identifies the norm of the adjoint with the norm
of the original Walsh rectangle even for nonsymmetric forms. -/
lemma norm_restricted_flip (E Y : Finset G) :
    ‖restricted Q.flip Y E‖ = ‖restricted Q E Y‖ := by
  have ht : Matrix.of (fun (x : E) (y : Y) ↦ χ Q.flip y x) =
      (Matrix.of fun (y : Y) (x : E) ↦ χ Q x y).conjTranspose := by
    ext x y
    change χ Q x y = conj (χ Q x y)
    exact (conj_χ Q x y).symm
  rw [restricted, restricted, ht, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_toContinuousLinearMap, norm_smul, norm_smul,
    ContinuousLinearMap.adjoint.norm_map]

/-- The same coset has positive intersection and size comparable to |A|.
The lower bound on its size uses m ≤ |H|, the upper bound uses m ≤ |A|. -/
lemma slice_scales (A : Finset G) (hA : A.Nonempty)
    (H : Submodule (ZMod 2) G) (v : G) (K : ℝ) (hK : 0 < K)
    (hoverlap :
      let L := (H : Set G).toFinite.toFinset
      (A.card : ℝ) * L.card ≤ K^23 * ((A ∩ (L + {v})).card : ℝ)^2) :
    let L := (H : Set G).toFinite.toFinset
    (A ∩ (L + {v})).Nonempty ∧
    (A.card : ℝ) ≤ K^23 * L.card ∧ (L.card : ℝ) ≤ K^23 * A.card := by
  let L := (H : Set G).toFinite.toFinset
  have hL : L.Nonempty := ⟨0, by simp [L, H.zero_mem]⟩
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hn : 0 < (L.card : ℝ) := by exact_mod_cast hL.card_pos
  let m : ℝ := (A ∩ (L + {v})).card
  change (A.card : ℝ) * L.card ≤ K^23 * m^2 at hoverlap
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hma : m ≤ A.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  have hmn : m ≤ L.card := by
    have h : (A ∩ (L + {v})).card ≤ (L + {v}).card := card_le_card inter_subset_right
    rw [card_add_singleton] at h
    exact Nat.cast_le.mpr h
  have bound {b : ℝ} (hb : m ≤ b) : (A.card : ℝ) * L.card ≤ K^23 * b^2 :=
    hoverlap.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hb 2) (pow_pos hK _).le)
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have hz : m = 0 := by simp [m, show A ∩ (L + {v}) = ∅ from h]
    rw [hz] at hoverlap
    exact (mul_pos ha hn).not_ge (by simpa using hoverlap)
  · apply le_of_mul_le_mul_right _ hn
    exact (bound hmn).trans_eq (by ring)
  · apply le_of_mul_le_mul_left _ ha
    exact (bound hma).trans_eq (by ring)

/-- One-sided inverse theorem from the actual normalized operator norm.
We retain the original set, its additive energy, the squared overlap, the
product bound and both size comparisons for a single affine witness. -/
theorem inverse_of_opNorm (hQ : Q.SeparatingLeft) (E Y : Finset G)
    (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K)
    (hlarge : (1 + log E.card) * δ ≤ ‖restricted Q E Y‖^2)
    (harea : (E.card : ℝ) * Y.card ≤ (Fintype.card G : ℝ) * δ^2 * K) :
    ∃ A ⊆ E, A.Nonempty ∧
      (Fintype.card G : ℝ) * δ ≤ (A.card : ℝ) * Y.card ∧
      (A.card : ℝ)^3 ≤ K * (A.addEnergy A : ℝ) ∧
      ∃ (H : Submodule (ZMod 2) G) (v : G),
        let L := (H : Set G).toFinite.toFinset
        let m : ℝ := (A ∩ (L + {v})).card
        (A.card : ℝ) * L.card ≤ K^23 * m^2 ∧
        (Fintype.card G : ℝ) * δ * L.card ≤ (Y.card : ℝ) * m^2 * K^23 ∧
        (A ∩ (L + {v})).Nonempty ∧
        (A.card : ℝ) ≤ K^23 * L.card ∧ (L.card : ℝ) ≤ K^23 * A.card := by
  obtain ⟨z, hz, heq⟩ := norm_witness Q E Y
  have hm : (1 + log E.card) * ((Fintype.card G : ℝ) * δ) ≤ mass Q E Y z := by
    rw [heq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg _)
  obtain ⟨A, hAE, hA, hsize, hen, H, v, hoverlap⟩ :=
    inverse_slice Q hQ E Y z hz δ K hδ hK hm harea
  exact ⟨A, hAE, hA, hsize, hen, H, v, hoverlap,
    slice_product (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsize hoverlap,
    slice_scales A hA H v K hK hoverlap⟩

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.fourth_moment
#print axioms ExplicitRIP.Walsh.vector_parseval
#print axioms ExplicitRIP.Walsh.vector_parseval_of_unit
#print axioms ExplicitRIP.Walsh.flat_of_unit
#print axioms ExplicitRIP.Walsh.two_sided_layer
#print axioms ExplicitRIP.Walsh.opNorm_of_flat
#print axioms ExplicitRIP.Walsh.flat_energy
#print axioms ExplicitRIP.Walsh.inverse_energy
#print axioms ExplicitRIP.Walsh.inverse_slice
#print axioms ExplicitRIP.Walsh.slice_product
#print axioms ExplicitRIP.Walsh.inverse_slice_product
#print axioms ExplicitRIP.Walsh.norm_restricted_flip
#print axioms ExplicitRIP.Walsh.inverse_of_opNorm
