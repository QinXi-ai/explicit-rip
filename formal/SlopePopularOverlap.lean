import SlopePopularImage

/-! # Extracting many multiplicative overlaps from a common quotient set -/

open Finset

namespace ExplicitRIP.Slope.Popular
noncomputable section

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] {L : ℝ}

/-- If the sets T(x) have at least half the size of the index set and
all lie in a small set Q, some T(y) meets many T(x) in large subsets. -/
lemma many_overlaps (S : Finset X) (Q : Finset Y) (T : X → Finset Y)
    (hs : 0 < (S.card : ℝ)) (hL : 0 < L)
    (hsub : ∀ x ∈ S, T x ⊆ Q) (hT : ∀ x ∈ S, (S.card : ℝ)/2 ≤ (T x).card)
    (hcap : ∀ x ∈ S, (T x).card ≤ S.card)
    (hQ : (Q.card : ℝ) ≤ L * S.card/32) :
    ∃ y ∈ S, ∃ G ⊆ S, (S.card : ℝ)/L ≤ G.card ∧
      ∀ x ∈ G, (S.card : ℝ)/L ≤ (T y ∩ T x).card := by
  let s : ℝ := S.card
  let M := fun y x ↦ ((T y ∩ T x).card : ℝ)
  let G := fun y ↦ S.filter fun x ↦ s/L ≤ M y x
  have hp : 0 < s := hs
  suffices ∃ y ∈ S, s/L ≤ (G y).card by
    obtain ⟨y, hy, hg⟩ := this
    exact ⟨y, hy, G y, filter_subset _ _, hg, fun x hx ↦ (mem_filter.mp hx).2⟩
  by_contra! hsmall
  have hupper (y : X) (hy : y ∈ S) :
      ∑ x ∈ S, M y x ≤ s*(s/L) + (s/L)*s := by
    have hpnt (x : X) (hx : x ∈ S) :
        M y x ≤ s/L + (if s/L ≤ M y x then s else 0) := by
      split
      · have hmx : M y x ≤ s := by
          exact Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (hcap x hx))
        exact hmx.trans (le_add_of_nonneg_left (by positivity))
      · rename_i h
        rw [add_zero]
        exact le_of_not_ge h
    have hu := sum_le_sum hpnt
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hu
    exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hsmall y hy).le hp.le))
  have hmass : s*(s/2) ≤ ∑ x ∈ S, ((T x).card : ℝ) := by
    have h := sum_le_sum hT
    rwa [sum_const, nsmul_eq_mul] at h
  have htot : ∑ y ∈ S, ∑ x ∈ S, M y x ≤ s*(s*(s/L) + (s/L)*s) := by
    have h := sum_le_sum hupper
    rwa [sum_const, nsmul_eq_mul] at h
  have hnn : 0 ≤ ∑ y ∈ S, ∑ x ∈ S, M y x :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have he : (s*(s/2))^2 ≤ s^4/16 := by
    calc
      _ ≤ (∑ x ∈ S, ((T x).card : ℝ))^2 := pow_le_pow_left₀ (by positivity) hmass _
      _ ≤ _ := intersection_moment S Q T hsub
      _ ≤ (L*s/32) * (s*(s*(s/L) + (s/L)*s)) :=
        mul_le_mul hQ htot hnn (by positivity)
      _ = _ := by field_simp; ring
  linarith only [he, pow_pos hp 4]

variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {W : ℝ}

/-- Multiply a common quotient by x to get an element of S and x/y times S. -/
private lemma overlap_image (S : Finset F) (P : F → F → Prop) [DecidableRel P]
    (x y : F) (hx : x ≠ 0) :
    let T := fun u ↦ (S.filter (P u)).image fun z ↦ z/u
    (T y ∩ T x).card ≤ (S ∩ S.image (fun z ↦ x/y*z)).card := by
  intro T
  apply card_le_card_of_injOn (fun r ↦ x*r) _ (fun _ _ _ _ h ↦ mul_left_cancel₀ hx h)
  intro r hr
  obtain ⟨hy, hx'⟩ := mem_inter.mp hr
  obtain ⟨u, hu, hu'⟩ := mem_image.mp hy
  obtain ⟨v, hv, hv'⟩ := mem_image.mp hx'
  refine mem_inter.mpr ⟨?_, mem_image.mpr ⟨u, (mem_filter.mp hu).1, ?_⟩⟩
  · change x*r ∈ S
    rw [← hv', mul_div_cancel₀ _ hx]
    exact (mem_filter.mp hv).1
  · rw [← hu']
    ring

variable [Fintype F] {A B C D : Finset F} {α β θ : F}

/-- Many multiplicative translates meet the original dense core. -/
lemma quotient_overlaps (hθ : θ ≠ 0) (hN : 0 < N) (hW : 0 < W) (hD : D.card ≤ N)
    (S : Finset F) (hz : 0 ∉ S) (hs : (N : ℝ)/(4*W) ≤ S.card)
    (h : ∀ x ∈ S, (S.card : ℝ)/2 ≤ (S.filter (Good B (near A C D α β θ) N W x)).card) :
    ∃ y ∈ S, ∃ G ⊆ S, (S.card : ℝ)/popL W ≤ G.card ∧
      ∀ x ∈ G, (S.card : ℝ)/popL W ≤ (S ∩ S.image (fun z ↦ x/y*z)).card := by
  let P := Good B (near A C D α β θ) N W
  let T := fun u ↦ (S.filter (P u)).image fun z ↦ z/u
  let Q := frequent D (fun p ↦ p.1/p.2) (threshold N W)
  have hnz (x : F) (hx : x ∈ S) : x ≠ 0 := fun he ↦ hz (he ▸ hx)
  have hsub (x : F) (_ : x ∈ S) : T x ⊆ Q := by
    intro r hr
    obtain ⟨z, hz', rfl⟩ := mem_image.mp hr
    exact quotient_frequent hθ (mem_filter.mp hz').2
  have hT (x : F) (hx : x ∈ S) : (S.card : ℝ)/2 ≤ (T x).card := by
    unfold T
    rw [card_image_of_injective _ (fun _ _ he ↦ (div_left_inj₀ (hnz x hx)).mp he)]
    exact h x hx
  have hcap (x : F) (_ : x ∈ S) : (T x).card ≤ S.card :=
    card_image_le.trans (card_filter_le _ _)
  have hpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
  have hL : 0 < popL W := by unfold popL; positivity
  obtain ⟨y, hy, G, hg, hc, hi⟩ := many_overlaps S Q T hpos hL hsub hT hcap
    (frequent_bound D _ S hN hW hD hs)
  exact ⟨y, hy, G, hg, hc, fun x hx ↦ (hi x hx).trans (Nat.cast_le.mpr
    (overlap_image S P x y (hnz x (hg hx))))⟩

end
end ExplicitRIP.Slope.Popular
