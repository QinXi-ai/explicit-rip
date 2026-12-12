import CubicBase
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Sumsets of dilates in the simultaneous sum and quotient bound

Ruzsa's triangle inequality transfers a large overlap into small growth.
Plünnecke's inequality then controls the four dilates needed to clear a
denominator. All cardinality bounds here are over the reals.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Slope.Ratio
noncomputable section

section Sumsets
variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Plünnecke's bound for an iterated sumset, with a real-valued premise. -/
lemma iterated_sum (S Y : Finset G) (k : ℕ) {a : ℝ} (hs : 0 < (S.card : ℝ))
    (h : ((S + Y).card : ℝ) ≤ a * S.card) :
    ((k • Y).card : ℝ) ≤ a ^ k * S.card := by
  have hn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp hs)
  have hp := (NNRat.cast_le (K := ℝ)).mpr (pluennecke_ruzsa_inequality_nsmul_add hn Y k)
  simp only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hs).mpr h) k) hs.le)

/-- A middle set of size at least s/L costs a factor L in the triangle inequality. -/
private lemma bridge (U V Z : Finset G) {s L a b : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hv : s / L ≤ V.card)
    (hu : ((U + V).card : ℝ) ≤ a * s) (hz : ((V + Z).card : ℝ) ≤ b * s) :
    ((U + Z).card : ℝ) ≤ a * b * L * s := by
  have ht : ((U + Z).card : ℝ) * V.card ≤ ((U + V).card : ℝ) * (V + Z).card := by
    exact_mod_cast ruzsa_triangle_inequality_add_add_add U V Z
  apply le_of_mul_le_mul_right _ hs
  calc
    _ ≤ ((U + Z).card : ℝ) * (V.card * L) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hv) (by positivity)
    _ = ((U + Z).card : ℝ) * V.card * L := by ring
    _ ≤ (a*s) * (b*s) * L := mul_le_mul_of_nonneg_right
      (ht.trans (mul_le_mul hu hz (by positivity) ((Nat.cast_nonneg _).trans hu))) hL.le
    _ = _ := by ring

private lemma union_cost (S A B : Finset G) {a b : ℝ}
    (ha : ((S + A).card : ℝ) ≤ a) (hb : ((S + B).card : ℝ) ≤ b) :
    ((S + (A ∪ B)).card : ℝ) ≤ a + b := by
  rw [Finset.add_union]
  exact (Nat.cast_le.mpr (card_union_le _ _)).trans (by rw [Nat.cast_add]; exact add_le_add ha hb)

end Sumsets

variable {F : Type} [Field F]

def ratios (T : Finset F) : Set F :=
  {z | ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ e ∈ T, c - e ≠ 0 ∧ (a - b) / (c - e) = z}

variable [DecidableEq F]

def dilate (t : F) (S : Finset F) := S.image (t * ·)

lemma mem_dilate {x t : F} {S : Finset F} (hx : x ∈ S) : t*x ∈ dilate t S :=
  mem_image_of_mem _ hx

lemma card_dilate {t : F} (ht : t ≠ 0) (S : Finset F) : (dilate t S).card = S.card :=
  card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel₀ ht h)

private lemma dilate_add (t : F) (S T : Finset F) :
    dilate t (S + T) = dilate t S + dilate t T := by
  ext w
  constructor
  · intro hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    rw [mul_add]
    exact add_mem_add (mem_dilate hy) (mem_dilate hz)
  · intro hw
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hw
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    rw [← mul_add]
    exact mem_dilate (add_mem_add ha hb)

private lemma dilate_mul (t z : F) (S : Finset F) :
    dilate (t*z) S = dilate t (dilate z S) := by
  simp only [dilate, image_image, Function.comp_def, mul_assoc]

/-- Growth at a multiplier with large overlap. -/
lemma overlap_bound (S : Finset F) (t : F) {L : ℝ} (hL : 0 < L)
    (hs : 0 < (S.card : ℝ)) (hi : (S.card : ℝ) / L ≤ (S ∩ dilate t S).card)
    (hadd : ((S + S).card : ℝ) ≤ L^2 * S.card) :
    ((S + dilate t S).card : ℝ) ≤ L^5 * S.card := by
  have hu : ((S + (S ∩ dilate t S)).card : ℝ) ≤ L^2 * S.card :=
    (Nat.cast_le.mpr (card_le_card (add_subset_add_left inter_subset_left))).trans hadd
  have hv : (((S ∩ dilate t S) + dilate t S).card : ℝ) ≤ L^2 * S.card := by
    apply le_trans (b := ((dilate t S + dilate t S).card : ℝ))
      (Nat.cast_le.mpr (card_le_card (add_subset_add_right inter_subset_right)))
    rw [← dilate_add]
    exact (Nat.cast_le.mpr card_image_le).trans hadd
  exact (bridge _ _ _ hs hL hi hu hv).trans_eq (by ring)

private lemma clear_denominator [CharP F 2] (S : Finset F) (a b c e : F) (hne : c-e ≠ 0) :
    dilate (c-e) (S + dilate ((a-b)/(c-e)) S) ⊆
      (4 : ℕ) • ((dilate a S ∪ dilate b S) ∪ (dilate c S ∪ dilate e S)) := by
  rw [show (4 : ℕ) = 2+2 from rfl, add_nsmul, two_nsmul]
  intro w hw
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
  obtain ⟨x, hx, q, hq, rfl⟩ := mem_add.mp hp
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
  have he : (c-e) * (x + (a-b)/(c-e)*y) = (a*y+b*y) + (c*x+e*x) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hne,
      CharTwo.sub_eq_add c e, CharTwo.sub_eq_add a b]
    ring
  rw [he]
  exact add_mem_add
    (add_mem_add (mem_union_left _ (mem_union_left _ (mem_dilate hy)))
      (mem_union_left _ (mem_union_right _ (mem_dilate hy))))
    (add_mem_add (mem_union_right _ (mem_union_left _ (mem_dilate hx)))
      (mem_union_right _ (mem_union_right _ (mem_dilate hx))))

/-- A ratio of two differences uses at most four distinct dilates. -/
lemma four_ratio [CharP F 2] (S T : Finset F) {L : ℝ} (hs : 0 < (S.card : ℝ))
    (ht : ∀ t ∈ T, ((S + dilate t S).card : ℝ) ≤ L^5 * S.card)
    (z : F) (hz : z ∈ ratios T) :
    ((S + dilate z S).card : ℝ) ≤ 4^4 * L^20 * S.card := by
  obtain ⟨a, ha, b, hb, c, hc, e, he, hne, rfl⟩ := hz
  let Y := (dilate a S ∪ dilate b S) ∪ (dilate c S ∪ dilate e S)
  have hY : ((S + Y).card : ℝ) ≤ (4 * L^5) * S.card :=
    (union_cost _ _ _ (union_cost _ _ _ (ht a ha) (ht b hb))
      (union_cost _ _ _ (ht c hc) (ht e he))).trans_eq (by ring)
  have hsub := card_le_card (clear_denominator S a b c e hne)
  rw [card_dilate hne] at hsub
  exact (Nat.cast_le.mpr hsub).trans ((iterated_sum S Y 4 hs hY).trans_eq (by ring))

/-- One translation of a ratio is paid for by the tripling bound. -/
lemma shifted_bound (S : Finset F) (z : F) {L : ℝ} (hs : 0 < (S.card : ℝ))
    (hadd : ((S + S).card : ℝ) ≤ L^2 * S.card)
    (hz : ((S + dilate z S).card : ℝ) ≤ 4^4 * L^20 * S.card) :
    ((S + dilate (1+z) S).card : ℝ) ≤ 4^4 * L^26 * S.card := by
  have hsub : S + dilate (1+z) S ⊆ (S + S) + dilate z S := by
    intro w hw
    obtain ⟨x, hx, p, hp, rfl⟩ := mem_add.mp hw
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    rw [add_mul, one_mul, ← add_assoc]
    exact add_mem_add (add_mem_add hx hy) (mem_dilate hy)
  have h3 := iterated_sum S S 3 hs hadd
  rw [show (3 : ℕ) = 2+1 from rfl, succ_nsmul, two_nsmul] at h3
  have hmid : (S.card : ℝ) / 1 ≤ S.card := by simp
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((bridge _ _ _ hs one_pos hmid h3 hz).trans_eq (by ring))

/-- One multiplication of a ratio uses tS as the middle set. -/
lemma multiplied_bound (S : Finset F) (t z : F) (ht : t ≠ 0)
    {L : ℝ} (hL : 1 ≤ L) (hs : 0 < (S.card : ℝ))
    (ht' : ((S + dilate t S).card : ℝ) ≤ L^5 * S.card)
    (hz : ((S + dilate z S).card : ℝ) ≤ 4^4 * L^20 * S.card) :
    ((S + dilate (t*z) S).card : ℝ) ≤ 4^4 * L^26 * S.card := by
  have hmid : (S.card : ℝ) / 1 ≤ (dilate t S).card := by simp [card_dilate ht]
  have hz' : ((dilate t S + dilate (t*z) S).card : ℝ) ≤ 4^4 * L^20 * S.card := by
    rwa [dilate_mul, ← dilate_add, card_dilate ht]
  calc
    _ ≤ _ := bridge _ _ _ hs one_pos hmid ht' hz'
    _ = 4^4 * L^25 * S.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (by norm_num)) hs.le

end
end ExplicitRIP.Slope.Ratio

#print axioms ExplicitRIP.Slope.Ratio.iterated_sum
#print axioms ExplicitRIP.Slope.Ratio.four_ratio
#print axioms ExplicitRIP.Slope.Ratio.shifted_bound
#print axioms ExplicitRIP.Slope.Ratio.multiplied_bound
