import SlopeGridFour

/-!
# Covering the hits outside the exceptional points

At an ordinary point every regular hit belongs to a row of size at most
two or a column of size at most one. The singular numerator and denominator
each require one additional choice.
-/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {F : Type} [Field F] [DecidableEq F]

private def rows (U : Finset F) (D : F → F → Finset F) (p : F × F) (v : F) :=
  U.filter fun u ↦ RegularHit D p u v

private def cols (V : Finset F) (D : F → F → Finset F) (p : F × F) (u : F) :=
  V.filter fun v ↦ RegularHit D p u v

private def small (s : Finset F) (n : ℕ) := if s.card ≤ n then s else ∅

omit [Field F] [DecidableEq F] in
private lemma small_card (s : Finset F) (n : ℕ) : (small s n).card ≤ n := by
  unfold small
  split
  · assumption
  · simp

/-- Numerator shifts allowed by the point alone. -/
def allowU (U V : Finset F) (D : F → F → Finset F) (p : F × F) :=
  insert (-p.2) (V.biUnion fun v ↦ small (rows U D p v) 2)

/-- Denominator shifts allowed by the point and the numerator shift. -/
def allowV (V : Finset F) (D : F → F → Finset F) (p : F × F) (u : F) :=
  insert (-p.1) (small (cols V D p u) 1)

theorem allowU_card (U V : Finset F) (D : F → F → Finset F) (p : F × F) :
    (allowU U V D p).card ≤ 2 * V.card + 1 := by
  unfold allowU
  refine (card_insert_le _ _).trans ?_
  rw [Nat.mul_comm]
  exact Nat.add_le_add_right
    (card_biUnion_le_card_mul _ _ 2 fun _ _ ↦ small_card _ _) _

theorem allowV_card (V : Finset F) (D : F → F → Finset F) (p : F × F) (u : F) :
    (allowV V D p u).card ≤ 2 := by
  unfold allowV
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (small_card _ 1) _)

omit [Field F] in
private lemma two_more {s : Finset F} {u : F} (hu : u ∈ s) (h : 2 < s.card) :
    ∃ u' ∈ s, ∃ u'' ∈ s, u' ≠ u ∧ u'' ≠ u ∧ u'' ≠ u' := by
  have h₁ := card_erase_of_mem hu
  obtain ⟨u', hu'⟩ := card_pos.mp (show 0 < (s.erase u).card by omega)
  have h₂ := card_erase_of_mem hu'
  obtain ⟨u'', hu''⟩ := card_pos.mp (show 0 < ((s.erase u).erase u').card by omega)
  obtain ⟨ha, hb⟩ := mem_erase.mp hu'
  obtain ⟨hc, hd⟩ := mem_erase.mp hu''
  exact ⟨u', hb, u'', (mem_erase.mp hd).2, ha, (mem_erase.mp hd).1, hc⟩

variable [Fintype F]

/-- The covering alternative includes both cases of singular division. -/
theorem hit_cover {U V : Finset F} {D : F → F → Finset F}
    {p : F × F} {u v : F} (hu : u ∈ U) (hv : v ∈ V) (hhit : slope p u v ∈ D u v) :
    p ∈ exceptional U V D ∨ u ∈ allowU U V D p ∨ v ∈ allowV V D p u := by
  by_cases hx : p.1+v = 0
  · exact Or.inr (Or.inr (mem_insert.mpr (Or.inl (eq_neg_of_add_eq_zero_right hx))))
  by_cases hy : p.2+u = 0
  · exact Or.inr (Or.inl (mem_insert.mpr (Or.inl (eq_neg_of_add_eq_zero_right hy))))
  have ha : RegularHit D p u v := ⟨hx, hy, hhit⟩
  have hr : u ∈ rows U D p v := mem_filter.mpr ⟨hu, ha⟩
  have hc : v ∈ cols V D p u := mem_filter.mpr ⟨hv, ha⟩
  by_cases hs : (rows U D p v).card ≤ 2
  · refine Or.inr (Or.inl (mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨v, hv, ?_⟩))))
    simpa only [small, ite_eq_left hs] using hr
  by_cases ht : (cols V D p u).card ≤ 1
  · refine Or.inr (Or.inr (mem_insert.mpr (Or.inr ?_)))
    simpa only [small, ite_eq_left ht] using hc
  obtain ⟨u', hu', u'', hu'', h₁, h₂, h₃⟩ := two_more hr (lt_of_not_ge hs)
  have h₄ := card_erase_of_mem hc
  obtain ⟨v', hv'⟩ := card_pos.mp (show 0 < ((cols V D p u).erase v).card by omega)
  obtain ⟨hne, hv'⟩ := mem_erase.mp hv'
  exact Or.inl (mem_exceptional hu (mem_filter.mp hu').1 (mem_filter.mp hu'').1 hv
    (mem_filter.mp hv').1 h₁ h₂ h₃ hne ha (mem_filter.mp hu').2 (mem_filter.mp hu'').2
    (mem_filter.mp hv').2)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.allowU_card
#print axioms ExplicitRIP.Slope.allowV_card
#print axioms ExplicitRIP.Slope.hit_cover

