import CubicAxisAverage
import CubicAxisDim
import CubicBuckets
import CubicPlaneBias

/-! # Small bias of the explicit cubic on all affine binary sources -/

open Module Finset ExplicitRIP.Walsh LinearMap

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2


variable {E : Type} [Field E] [Fintype E] [Algebra k E] [CharP E 2]

private lemma independent_axes (b : Basis (Fin 3) E (Fin 3 → E))
    (W : Submodule k (Fin 3 → E)) (ℓ : E →ₗ[k] k) (hℓ : ℓ ≠ 0)
    (hn : Odd (finrank k E)) (hn' : 100 ≤ finrank k E)
    (hr : 147*finrank k E ≤ 100*finrank k W) (hr' : 2*finrank k W ≤ 3*finrank k E)
    (hR : 3*brank (polar ℓ (b 0)) W ≤ finrank k E)
    (h1 : finrank k (axisSpace W (b 0)) ≤ finrank k (axisSpace W (b 1)))
    (h2 : finrank k (axisSpace W (b 0)) ≤ finrank k (axisSpace W (b 2)))
    {η : ℝ} (hfail : 4 * Real.sqrt ((finrank k W : ℝ)+1) *
      (2 : ℝ) ^ ((4 * (finrank k E : ℝ)-3 * (finrank k W : ℝ))/8) < η)
    (ha : η^2 * (pts W).card ≤
      ∑ x ∈ pts W, (2:ℝ)^(-((brank (polar ℓ x) W : ℝ)/2))) : False := by
  classical
  let A₀ := axisSpace W (b 0)
  let R (z : E) := brank (polar ℓ (z • b 0)) W
  have hbig : 30 * finrank k E ≤ 100 * finrank k A₀ := by
    have hl := axis_lower b W ℓ hℓ 1 one_ne_zero
    rw [one_smul] at hl
    unfold A₀
    omega
  obtain ⟨l, d, hc, hd, hg⟩ := axis_bucket (pts A₀) R hr hr' hn' hfail
    (card_pts A₀) hbig (fun _ _ ↦ brank_le _ _) (axis_average ℓ W (b 0) (b.ne_zero 0) ha)
  let D := (pts A₀).filter fun z ↦ z ≠ 0 ∧ R z = l
  have h0 (z : E) (hz : z ∈ D) := (mem_filter.mp hz).2.1
  have hl (z : E) (hz : z ∈ D) : brank (polar ℓ (z • b 0)) W = l :=
    (mem_filter.mp hz).2.2
  have hcard : 0 < D.card := lt_of_lt_of_le (by positivity : 0 < 2^d) hc
  obtain ⟨z, hz⟩ := card_pos.mp hcard
  have hb := axis_lower b W ℓ hℓ z (h0 z hz)
  rw [hl z hz] at hb
  obtain ⟨A, B, τ, ht, hA, hB, hs, hp⟩ := axis_rectangle b W ℓ hℓ
  refine rectangle_false A B D τ ht hn hn' hr hr' (h1.trans hA) (h2.trans hB)
    hs hd hc h0 hb hg ?_
  intro a ha
  rw [← hl a ha]
  exact hp a (h0 a ha)

/-- In odd degree at least 100 the cubic has the stated bias simultaneously
for every affine source in the interval and every nonzero output test. -/
theorem cubic_bias (hn : Odd (finrank k E)) (hn' : 100 ≤ finrank k E) :
    CubicBias E := by
  classical
  intro W x₀ ℓ hℓ hr hr'
  by_contra! h
  have hfail := (lt_div_iff₀ (pts_pos W)).mpr h
  let R (v : Fin 3 → E) := brank (polar ℓ v) W
  let D := (pts W).filter (fun v ↦ 3 * R v ≤ finrank k E)
  have ha := average_polar W x₀ ℓ
  rcases axes_or_plane D (fun v ↦ finrank k (axisSpace W v)) with
    ⟨H, hH, hsub⟩ | ⟨b, hb, h1, h2⟩
  · let U := W ⊓ H.restrictScalars k
    have hs : D ⊆ pts U := fun x hx ↦
      mem_pts.mpr ⟨mem_pts.mp (mem_filter.mp hx).1, hsub _ hx⟩
    have hc : D.card ≤ 2^finrank k U := (card_le_card hs).trans_eq (card_pts U)
    have hd := low_count (pts W) R hr hr' hn' hfail (card_pts W) ha (finrank k U) hc
    exact h.not_ge (plane_bias H hH W x₀ ℓ hℓ hn' hr hr' hd)
  · exact independent_axes b W ℓ hℓ hn hn' hr hr' (mem_filter.mp (hb 0)).2
      h1 h2 hfail ha

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.cubic_bias
