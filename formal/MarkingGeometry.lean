import MarkingLines

/-!
# Marking directions of geometric lines

The line indexed by (t,y,p) consists of (p + tw,y,w). Projection of
a line mark to its first coordinate gives a direction mark, uniform in
any additional indices of the physical point.
-/

open Finset
open scoped Classical

namespace ExplicitRIP.Marking
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def onLine (i : F × V × V) (x : V × V × V) : Prop :=
  x.2.1 = i.2.1 ∧ x.1 = i.2.2 + i.1 • x.2.2

/-- Distinct lines of the coordinate model have at most one common point. -/
theorem line_intersection (S : Finset (V × V × V)) {i j : F × V × V} (hne : i ≠ j) :
    (S.filter (fun x ↦ onLine i x ∧ onLine j x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨-, ⟨hxi, hxi'⟩, hxj, hxj'⟩ := mem_filter.mp hx
  obtain ⟨-, ⟨hyi, hyi'⟩, -, hyj'⟩ := mem_filter.mp hy
  have ht : i.1 ≠ j.1 := by
    intro he
    apply hne
    refine Prod.ext he (Prod.ext (hxi.symm.trans hxj) ?_)
    rw [he] at hxi'
    exact add_right_cancel (hxi'.symm.trans hxj')
  have hi : x.1 - y.1 = i.1 • (x.2.2 - y.2.2) := by
    rw [hxi', hyi', smul_sub, add_sub_add_left_eq_sub]
  have hj : x.1 - y.1 = j.1 • (x.2.2 - y.2.2) := by
    rw [hxj', hyj', smul_sub, add_sub_add_left_eq_sub]
  have hzero : (i.1 - j.1) • (x.2.2 - y.2.2) = 0 := by
    rw [sub_smul, ← hi, ← hj, sub_self]
  have hw := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht))
  refine Prod.ext ?_ (Prod.ext (hxi.trans hyi.symm) hw)
  rw [hxi', hyi', hw]

/-- Recording the slope of an incident marked line suffices for the
weighted occupancy bound on every eligible line. -/
theorem mark_geometric_lines [DecidableEq F] (S : Finset (V × V × V))
    (L : Finset (F × V × V)) (c : F × V × V → ℝ) {t : ℝ} (ht : 0 < t)
    (hc : ∀ i ∈ L, 0 ≤ c i) (hsum : ∑ i ∈ L, c i < t) :
    ∃ M : (V × V × V) → Finset F, (∀ x, (M x).card ≤ 1) ∧
      (∀ x ∉ S, M x = ∅) ∧
      (∀ x, ∀ a ∈ M x, ∃ i ∈ L, onLine i x ∧ i.1 = a) ∧
      ∀ i ∈ L, c i * ((S.filter (fun x ↦ onLine i x ∧ i.1 ∉ M x)).card : ℝ) < t := by
  obtain ⟨N, hN, hout, hbound⟩ := mark_lines S L onLine c ht hc hsum
    (fun _ _ _ _ h ↦ line_intersection S h)
  refine ⟨fun x ↦ (N x).image Prod.fst, fun x ↦ card_image_le.trans (hN x).2,
    fun x hx ↦ by simp [hout x hx], ?_, ?_⟩
  · intro x a ha
    obtain ⟨i, hi, he⟩ := mem_image.mp ha
    obtain ⟨hil, hxi⟩ := mem_filter.mp ((hN x).1 hi)
    exact ⟨i, hil, hxi, he⟩
  · intro i hi
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
      (hc i hi)) (hbound i hi)
    intro x hx
    obtain ⟨hx, hxi, hnot⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hxi, fun h ↦ hnot (mem_image_of_mem _ h)⟩

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.line_intersection
#print axioms ExplicitRIP.Marking.mark_geometric_lines
