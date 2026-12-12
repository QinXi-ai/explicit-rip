import SlopeRatioSets

/-!
# Escaping a proper ratio set

If a translation by one and all the specified dilations preserve R, their
action on additive shifts of R extends to the whole generated field. In
the application a proper subfield cannot contain the set of multipliers.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Slope.Ratio
noncomputable section

variable {F : Type} [Field F] [Fintype F]

private lemma permutes {T : Set F} {x : F} (hx : x ≠ 0)
    (h : ∀ y ∈ T, x*y ∈ T) : ∀ y ∈ T, ∃ z ∈ T, x*z = y := by
  have hm : Set.MapsTo (x * ·) T T := fun _ hy ↦ h _ hy
  have hi : Set.InjOn (x * ·) T := fun _ _ _ _ he ↦ mul_left_cancel₀ hx he
  exact ((T.toFinite.injOn_iff_bijOn_of_mapsTo hm).mp hi).surjOn

private lemma generates (T : Finset F) (hproper : ∀ K : Subfield F, K ≠ ⊤ → Nat.card K < T.card) :
    Subfield.closure (T : Set F) = ⊤ := by
  let K := Subfield.closure (T : Set F)
  have hTK : ∀ t ∈ T, t ∈ K := fun _ ht ↦ Subfield.subset_closure ht
  have h := Nat.card_le_card_of_injective (fun x : T ↦ (⟨x, hTK _ x.2⟩ : K))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun y : K ↦ (y : F)) he))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  by_contra hne
  exact (hproper K hne).not_ge h

variable [CharP F 2]

/-- A nonempty set containing zero that is stable under translation by
one and under the specified dilations must be the entire field. -/
private lemma stable_full (T : Finset F) (R : Set F) (hzero : 0 ∈ R)
    (hproper : ∀ K : Subfield F, K ≠ ⊤ → Nat.card K < T.card)
    (hadd : ∀ r ∈ R, 1 + r ∈ R) (hmul : ∀ t ∈ T, ∀ r ∈ R, t * r ∈ R) :
    R = Set.univ := by
  let P : Set F := {a | ∀ r ∈ R, a + r ∈ R}
  have hP : (0 : F) ∈ P := fun r hr ↦ by simpa using hr
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ Subfield.closure (T : Set F) := by
    rw [generates T hproper]
    exact Subfield.mem_top x
  have hkeep : ∀ a ∈ P, x*a ∈ P := by
    refine Subfield.closure_induction
      (motive := fun z _ ↦ ∀ a ∈ P, z*a ∈ P) ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro t ht a ha
      by_cases ht0 : t = 0
      · rw [ht0, zero_mul]
        exact hP
      intro r hr
      obtain ⟨v, hv, rfl⟩ := permutes ht0 (hmul t ht) r hr
      rw [← mul_add]
      exact hmul t ht _ (ha _ hv)
    · intro a ha
      rwa [one_mul]
    · intro u v _ _ hu hv a ha r hr
      rw [add_mul, add_assoc]
      exact hu _ ha _ (hv _ ha _ hr)
    · intro u _ hu
      rwa [CharTwo.neg_eq]
    · intro u _ hu a ha
      by_cases h0 : u = 0
      · rw [h0, inv_zero, zero_mul]
        exact hP
      obtain ⟨v, hv, rfl⟩ := permutes h0 hu a ha
      rwa [inv_mul_cancel_left₀ h0]
    · intro u v _ _ hu hv a ha
      rw [mul_assoc]
      exact hu _ (hv _ ha)
  simpa only [mul_one, add_zero] using hkeep 1 hadd 0 hzero

/-- One translation or one dilation leaves a proper ratio set. -/
theorem escape (T : Finset F) (hT : 1 < T.card)
    (hproper : ∀ K : Subfield F, K ≠ ⊤ → Nat.card K < T.card)
    (hne : ratios T ≠ Set.univ) :
    (∃ z ∈ ratios T, 1 + z ∉ ratios T) ∨
      ∃ t ∈ T, ∃ z ∈ ratios T, t*z ∉ ratios T := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hT
  have hzero : 0 ∈ ratios T := ⟨a, ha, a, ha, a, ha, b, hb, sub_ne_zero.mpr hab, by simp⟩
  by_contra! h
  exact hne (stable_full T _ hzero hproper h.1 h.2)

omit [CharP F 2] [Fintype F] in
/-- Scaling a set by a common nonzero denominator does not change its
ratios of differences. A slope outside these ratios separates all pairs
of the original set. -/
theorem outside_square [DecidableEq F] (S T : Finset F) (hsub : T ⊆ S)
    {x₀ : F} (hx₀ : x₀ ≠ 0) (u : F) (hu : u ∉ ratios (T.image (· / x₀))) :
    (T.card : ℝ)^2 ≤ ((S + dilate u S).card : ℝ) := by
  let f (p : F × F) := p.1 + u*p.2
  have hmap : Set.MapsTo f (T ×ˢ T : Finset (F × F)) (S + dilate u S : Finset F) := by
    intro p hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact add_mem_add (hsub ha) (mem_dilate (hsub hb))
  have hinj : Set.InjOn f (T ×ˢ T : Finset (F × F)) := by
    rintro ⟨a,b⟩ hp ⟨c,e⟩ hq h
    change a + u*b = c + u*e at h
    by_cases hbe : b = e
    · subst e
      rw [add_right_cancel h]
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨hc, he⟩ := mem_product.mp hq
    apply (hu ?_).elim
    refine ⟨c/x₀, mem_image_of_mem _ hc, a/x₀, mem_image_of_mem _ ha,
      b/x₀, mem_image_of_mem _ hb, e/x₀, mem_image_of_mem _ he, ?_, ?_⟩
    · rw [← sub_div]
      exact div_ne_zero (sub_ne_zero.mpr hbe) hx₀
    rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ hx₀,
      div_eq_iff (sub_ne_zero.mpr hbe), mul_sub, sub_eq_sub_iff_add_eq_add]
    exact h.symm.trans (add_comm _ _)
  have hcard := card_le_card_of_injOn f hmap hinj
  rw [card_product] at hcard
  rw [sq]
  exact_mod_cast hcard

end
end ExplicitRIP.Slope.Ratio

#print axioms ExplicitRIP.Slope.Ratio.escape
#print axioms ExplicitRIP.Slope.Ratio.outside_square
