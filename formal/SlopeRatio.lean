import SlopeRatioEnergy
import SlopeRatioEscape

/-!
# Simultaneous small sumsets and large multiplicative overlaps

This is the ratio-set contradiction for the four-list estimate. The
hypotheses are finite inequalities, so no asymptotic assumptions enter
the argument. The additive losses are L⁵ for a popular multiplier, L²⁰
for a ratio, and at most L²⁶ for a scalar outside the ratio set.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Slope
noncomputable section

open Ratio

private lemma outside_gap {s L : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hsize : 2 * 4^4 * L^28 < s) :
    4^4 * L^26 * s < (s/L)^2 := by
  rw [div_pow]
  apply (lt_div_iff₀ (pow_pos hL 2)).mpr
  calc
    _ = (4^4 * L^28) * s := by ring
    _ < s * s := mul_lt_mul_of_pos_right (by linarith only [hsize, pow_pos hL 28]) hs
    _ = _ := (sq _).symm

/-- No such pair of sets can exist. For the full ratio set we average
collisions. Otherwise a single step escapes it and separates all ordered
pairs of E'. -/
theorem ratio_false {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (S E' : Finset F) (x₀ : F) (L : ℝ) (hx₀ : x₀ ≠ 0) (hzero : 0 ∉ S) (hsub : E' ⊆ S)
    (hL : 1 ≤ L) (hs : 0 < (S.card : ℝ)) (hE : (S.card : ℝ) / L ≤ E'.card)
    (hI : ∀ x ∈ E', (S.card : ℝ) / L ≤ (S ∩ S.image (fun y ↦ x / x₀ * y)).card)
    (hadd : ((S + S).card : ℝ) ≤ L^2 * S.card)
    (hsize : 2 * 4^4 * L^28 < (S.card : ℝ))
    (hfield : 2 * 4^4 * L^20 * S.card < (Fintype.card F : ℝ))
    (hproper : ∀ K : Subfield F, K ≠ ⊤ → (Nat.card K : ℝ) < (S.card : ℝ) / L) :
    False := by
  let T := E'.image (· / x₀)
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ht : ∀ t ∈ T, ((S + dilate t S).card : ℝ) ≤ L^5 * S.card := by
    intro t ht'
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht'
    exact overlap_bound S _ hp hs (hI x hx) hadd
  have hratio := four_ratio S T hs ht
  by_cases hfull : ratios T = Set.univ
  · have h20 : 2 * 4^4 * L^20 < (S.card : ℝ) := by
      linarith only [hsize, pow_le_pow_right₀ hL (show 20 ≤ 28 by decide)]
    have hsmall : 2 * (4^4 * L^20 * S.card) < (S.card : ℝ)^2 := by
      rw [sq]
      linarith only [mul_lt_mul_of_pos_right h20 hs]
    have hsmall' : 2 * (4^4 * L^20 * S.card) < (Fintype.card F : ℝ) := by
      linarith only [hfield]
    obtain ⟨z, hz⟩ := exists_large_sum S _ (by positivity) hsmall hsmall'
    exact hz.not_ge (hratio z (by rw [hfull]; exact Set.mem_univ _))
  have hT : T.card = E'.card :=
    card_image_of_injective E' (fun _ _ h ↦ (div_left_inj₀ hx₀).mp h)
  have hlarge : 1 < T.card := by
    have h1 : L ≤ L^28 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 28 by decide)
    have hgt : (1 : ℝ) < (S.card : ℝ) / L := by
      apply (lt_div_iff₀ hp).mpr
      linarith only [hsize, h1, hp]
    rw [hT]
    exact_mod_cast hgt.trans_le hE
  have hgen : ∀ K : Subfield F, K ≠ ⊤ → Nat.card K < T.card := by
    intro K hK
    rw [hT]
    exact Nat.cast_lt.mp ((hproper K hK).trans_le hE)
  obtain ⟨u, hu, hupper⟩ : ∃ u ∉ ratios T, ((S + dilate u S).card : ℝ) ≤
      4^4 * L^26 * S.card := by
    rcases escape T hlarge hgen hfull with ⟨z, hz, hout⟩ | ⟨t, ht', z, hz, hout⟩
    · exact ⟨1 + z, hout, shifted_bound S z hs hadd (hratio z hz)⟩
    · have ht0 : t ≠ 0 := by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ht'
        exact div_ne_zero (fun h ↦ hzero (h ▸ hsub hx)) hx₀
      exact ⟨t*z, hout, multiplied_bound S t z ht0 hL hs (ht t ht') (hratio z hz)⟩
  have hlower := (pow_le_pow_left₀ (by positivity) hE 2).trans
    (outside_square S E' hsub hx₀ u hu)
  exact (outside_gap hp hs hsize).not_ge (hlower.trans hupper)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.ratio_false
