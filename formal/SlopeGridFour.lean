import SlopePopularBase

/-!
# Four regular hits on a grid of slopes

Three choices of numerator shift at one denominator and one further
denominator determine a simultaneous sum and quotient constraint.
The first two slopes recover the original point. When the numerator
in the quotient constraint vanishes, the second slope is fixed, at a
cost of at most N points for the pattern.
-/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {F : Type} [Field F]

/-- Division in the field returns zero when the denominator is zero. -/
def slope (p : F × F) (u v : F) := (p.2 + u) / (p.1 + v)

@[simp] theorem slope_singular (p : F × F) (u : F) : slope p u (-p.1) = 0 := by
  simp [slope]

private lemma slope_mul (p : F × F) (u v : F) (hx : p.1+v ≠ 0) :
    slope p u v * (p.1+v) = p.2+u :=
  div_mul_cancel₀ _ hx

private lemma slope_sub (p : F × F) (u u' v : F) (hx : p.1+v ≠ 0) :
    (slope p u' v - slope p u v) * (p.1+v) = u'-u := by
  rw [sub_mul, slope_mul p u' v hx, slope_mul p u v hx]
  ring

/-- Two distinct numerator shifts at one nonsingular denominator
determine both coordinates. -/
theorem recover (p q : F × F) {u u' v : F} (hu : u' ≠ u)
    (hp : p.1+v ≠ 0) (hq : q.1+v ≠ 0)
    (ha : slope p u v = slope q u v) (hb : slope p u' v = slope q u' v) : p = q := by
  have h := slope_sub p u u' v hp
  rw [ha, hb] at h
  have hn : slope q u' v - slope q u v ≠ 0 := by
    intro he
    rw [he, zero_mul] at h
    exact hu (sub_eq_zero.mp h.symm)
  have hx := mul_left_cancel₀ hn (h.trans (slope_sub q u u' v hq).symm)
  have hy := slope_mul p u v hp
  rw [ha, hx, slope_mul q u v hq] at hy
  exact Prod.ext (add_right_cancel hx) (add_right_cancel hy.symm)

private lemma third_slope (p : F × F) {u u' u'' v β : F} (hx : p.1+v ≠ 0)
    (hβ : β * (u'-u) = u''-u) :
    (1-β) * slope p u v + β * slope p u' v = slope p u'' v := by
  apply mul_right_cancel₀ hx
  rw [add_mul, mul_assoc, mul_assoc β, slope_mul p u v hx, slope_mul p u' v hx,
    slope_mul p u'' v hx]
  linear_combination hβ

/-- With θ=(v-v')/(u'-u) this identity works in every characteristic.
In characteristic two the numerator is also v'-v. -/
private lemma fourth_slope (p : F × F) {u u' v v' θ : F}
    (hx : p.1+v ≠ 0) (hy : p.2+u ≠ 0) (hθ : θ * (u'-u) = v-v') :
    (1-θ * slope p u' v) / slope p u v = (slope p u v')⁻¹ - θ := by
  apply (div_eq_iff (div_ne_zero hy hx)).mpr
  apply mul_right_cancel₀ hx
  rw [sub_mul, one_mul, mul_assoc, mul_assoc, slope_mul p u' v hx,
    div_mul_cancel₀ _ hx, sub_mul, slope, inv_div, div_mul_cancel₀ _ hy]
  linear_combination -hθ

variable [DecidableEq F]

/-- The two singular choices are charged separately in the covering step. -/
abbrev RegularHit (D : F → F → Finset F) (p : F × F) (u v : F) : Prop :=
  p.1+v ≠ 0 ∧ p.2+u ≠ 0 ∧ slope p u v ∈ D u v

variable [Fintype F] {N : ℕ} {W : ℝ}

private def fourPoints (D : F → F → Finset F) (u u' u'' v v' : F) : Finset (F × F) :=
  univ.filter fun p ↦ RegularHit D p u v ∧ RegularHit D p u' v ∧
    RegularHit D p u'' v ∧ RegularHit D p u v'

private lemma fourPoints_card (hfour : FourLists F N W) {D : F → F → Finset F}
    {u u' u'' v v' : F} (hu : u' ≠ u) (hu' : u'' ≠ u) (hu'' : u'' ≠ u') (hv : v' ≠ v)
    (hA : (D u v).card ≤ N) (hB : (D u' v).card ≤ N) (hC : (D u'' v).card ≤ N)
    (hD : (D u v').card ≤ N) :
    ((fourPoints D u u' u'' v v').card : ℝ) ≤ (N : ℝ)^2/W + N := by
  let β := (u''-u)/(u'-u)
  let θ := (v-v')/(u'-u)
  let L := (D u v').image (fun t ↦ t⁻¹ - θ)
  have hd := sub_ne_zero.mpr hu
  have hβ : β * (u'-u) = u''-u := div_mul_cancel₀ _ hd
  have hθ : θ * (u'-u) = v-v' := div_mul_cancel₀ _ hd
  have hb : β ≠ 0 := div_ne_zero (sub_ne_zero.mpr hu') hd
  have ht : θ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hv.symm) hd
  have ha : 1 - β ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, one_mul] at hβ
    exact hu'' (sub_left_inj.mp hβ.symm)
  let R := fourPairs (D u v) (D u' v) (D u'' v) L (1-β) β θ
  let T := D u v ×ˢ ({θ⁻¹} : Finset F)
  let f : F × F → F × F := fun p ↦ (slope p u v, slope p u' v)
  have hmaps : Set.MapsTo f ↑(fourPoints D u u' u'' v v') ↑(R ∪ T) := by
    intro p hp
    obtain ⟨_, ⟨hx, hy, h₁⟩, ⟨_, _, h₂⟩, ⟨_, _, h₃⟩, _, _, h₄⟩ := mem_filter.mp hp
    change (slope p u v, slope p u' v) ∈ R ∪ T
    by_cases he : 1 - θ * slope p u' v = 0
    · have hfix : slope p u' v = θ⁻¹ := by
        apply mul_left_cancel₀ ht
        rw [mul_inv_cancel₀ ht, ← sub_eq_zero.mp he]
      exact mem_union_right _ (mem_product.mpr ⟨h₁, mem_singleton.mpr hfix⟩)
    · refine mem_union_left _ (mem_fourPairs.mpr ⟨h₁, h₂, ?_, ?_, mul_ne_zero (div_ne_zero hy hx) he⟩)
      · rwa [third_slope p hx hβ]
      · rw [fourth_slope p hx hy hθ]
        exact mem_image_of_mem _ h₄
  have hinj : Set.InjOn f ↑(fourPoints D u u' u'' v v') := by
    intro p hp q hq he
    exact recover p q hu (mem_filter.mp hp).2.1.1 (mem_filter.mp hq).2.1.1
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hR : (R.card : ℝ) < (N : ℝ)^2/W :=
    hfour _ _ _ _ hA hB hC (card_image_le.trans hD) _ _ _ ha hb ht
  have hT : T.card ≤ N := by simpa [T] using hA
  have hcard := (card_le_card_of_injOn f hmaps hinj).trans (card_union_le R T)
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add]
  exact add_le_add hR.le (Nat.cast_le.mpr hT)

private def patterns (U V : Finset F) : Finset (F × F × F × F × F) :=
  (U ×ˢ U ×ˢ U ×ˢ V ×ˢ V).filter fun q ↦
    q.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.2.2 ≠ q.2.2.2.1

/-- Points admitting three regular hits at one v and a second hit at
the same u and a different v. -/
def exceptional (U V : Finset F) (D : F → F → Finset F) : Finset (F × F) :=
  (patterns U V).biUnion fun q ↦ fourPoints D q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

lemma mem_exceptional {U V : Finset F} {D : F → F → Finset F}
    {p : F × F} {u u' u'' v v' : F}
    (hu : u ∈ U) (hu' : u' ∈ U) (hu'' : u'' ∈ U) (hv : v ∈ V) (hv' : v' ∈ V)
    (h₁ : u' ≠ u) (h₂ : u'' ≠ u) (h₃ : u'' ≠ u') (h₄ : v' ≠ v)
    (ha : RegularHit D p u v) (hb : RegularHit D p u' v)
    (hc : RegularHit D p u'' v) (hd : RegularHit D p u v') :
    p ∈ exceptional U V D := by
  refine mem_biUnion.mpr ⟨(u,u',u'',v,v'), mem_filter.mpr ⟨?_, h₁, h₂, h₃, h₄⟩,
    mem_filter.mpr ⟨mem_univ _, ha, hb, hc, hd⟩⟩
  simp only [mem_product, hu, hu', hu'', hv, hv', and_self]

/-- A union bound over the grid costs three numerator choices and
two denominator choices. -/
theorem exceptional_card (hfour : FourLists F N W) (hW : 1 ≤ W) (U V : Finset F)
    (D : F → F → Finset F) (hD : ∀ u ∈ U, ∀ v ∈ V, (D u v).card ≤ N) :
    ((exceptional U V D).card : ℝ) ≤
      (U.card : ℝ)^3 * (V.card : ℝ)^2 * ((N : ℝ)^2/W + N) := by
  have hsize : ((patterns U V).card : ℝ) ≤ (U.card : ℝ)^3 * (V.card : ℝ)^2 := by
    unfold patterns
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans_eq ?_
    simp only [card_product, Nat.cast_mul]
    ring
  unfold exceptional
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsize (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨hu, hu', hu'', hv, hv', h₁, h₂, h₃, h₄⟩ :
      q.1 ∈ U ∧ q.2.1 ∈ U ∧ q.2.2.1 ∈ U ∧ q.2.2.2.1 ∈ V ∧ q.2.2.2.2 ∈ V ∧
      q.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.1 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.2.2 ≠ q.2.2.2.1 := by
    simpa only [patterns, mem_filter, mem_product, and_assoc] using hq
  exact fourPoints_card hfour h₁ h₂ h₃ h₄ (hD _ hu _ hv) (hD _ hu' _ hv)
    (hD _ hu'' _ hv) (hD _ hu _ hv')

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.recover
#print axioms ExplicitRIP.Slope.exceptional_card

