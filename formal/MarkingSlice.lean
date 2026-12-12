import MarkingGeometry
import MarkingEnergy

/-!
# Right lines in a fixed second-coordinate slice

The direction label a names the slope a+g. A line is indexed by (a,p),
and its points are (p+(a+g)w,w). An ordinary point on a candidate line
must also lie on a candidate of a different direction.
-/

open Finset
open scoped Classical

namespace ExplicitRIP.Marking
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def onSlice (g : F) (i : F × V) (x : V × V) : Prop :=
  x.1 = i.2 + (i.1+g) • x.2

theorem slice_intersection (S : Finset (V × V)) (g : F) {i j : F × V} (hne : i ≠ j) :
    (S.filter (fun x ↦ onSlice g i x ∧ onSlice g j x)).card ≤ 1 := by
  let f (x : V × V) := (x.1, (0 : V), x.2)
  let line (i : F × V) := (i.1+g, (0 : V), i.2)
  have hl : line i ≠ line j := by
    intro he
    exact hne (Prod.ext (add_right_cancel (congrArg Prod.fst he))
      (congrArg (fun z : F × V × V ↦ z.2.2) he))
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx, hxi, hxj⟩ := mem_filter.mp hx
  obtain ⟨hy, hyi, hyj⟩ := mem_filter.mp hy
  have he : f x = f y := card_le_one.mp (line_intersection (S.image f) hl) _
    (mem_filter.mpr ⟨mem_image_of_mem _ hx, ⟨rfl, hxi⟩, rfl, hxj⟩) _
    (mem_filter.mpr ⟨mem_image_of_mem _ hy, ⟨rfl, hyi⟩, rfl, hyj⟩)
  exact Prod.ext (congrArg (fun z : V × V × V ↦ z.1) he)
    (congrArg (fun z : V × V × V ↦ z.2.2) he)

variable [DecidableEq F]

/-- Mark the group label rather than its translate by g. -/
theorem mark_slice_lines (S : Finset (V × V)) (D : Finset F) (L : Finset (F × V))
    (g : F) (c : F × V → ℝ) {t : ℝ} (hD : ∀ i ∈ L, i.1 ∈ D)
    (ht : 0 < t) (hc : ∀ i ∈ L, 0 ≤ c i) (hsum : ∑ i ∈ L, c i < t) :
    ∃ M : (V × V) → Finset F, (∀ x, M x ⊆ D ∧ (M x).card ≤ 1) ∧
      (∀ x ∉ S, M x = ∅) ∧
      ∀ i ∈ L, c i * ((S.filter (fun x ↦ onSlice g i x ∧ i.1 ∉ M x)).card : ℝ) < t := by
  obtain ⟨N, hN, hout, hbound⟩ := mark_lines S L (onSlice g) c ht hc hsum
    (fun _ _ _ _ h ↦ slice_intersection S g h)
  refine ⟨fun x ↦ (N x).image Prod.fst, fun x ↦ ⟨?_, card_image_le.trans (hN x).2⟩,
    fun x hx ↦ by simp [hout x hx], ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact hD i (mem_filter.mp ((hN x).1 hi)).1
  · intro i hi
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
      (hc i hi)) (hbound i hi)
    intro x hx
    obtain ⟨hx, hxi, hnot⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hxi, fun h ↦ hnot (mem_image_of_mem _ h)⟩

def candidateDirections (C : Finset (F × V)) (g : F) (x : V × V) : Finset F :=
  (C.filter (fun i ↦ onSlice g i x)).image Prod.fst

/-- On a candidate line, the ordinary points inject into the candidates
of other directions. -/
theorem ordinary_candidate_le (S : Finset (V × V)) (C : Finset (F × V)) (g : F)
    (first : V × V → Finset F) {i : F × V} (hi : i ∈ C) :
    (S.filter (fun x ↦ onSlice g i x ∧
      i.1 ∉ special (candidateDirections C g) first x)).card ≤
      (C.filter (fun j ↦ j.1 ≠ i.1)).card := by
  let A := S.filter (fun x ↦ onSlice g i x ∧ i.1 ∉ special (candidateDirections C g) first x)
  let B := C.filter (fun j ↦ j.1 ≠ i.1)
  have hex (x : A) : ∃ j ∈ B, onSlice g j x := by
    obtain ⟨-, hxi, hmiss⟩ := mem_filter.mp x.2
    have hx : i.1 ∈ candidateDirections C g x :=
      mem_image_of_mem _ (mem_filter.mpr ⟨hi, hxi⟩)
    by_contra! h
    have he : candidateDirections C g x = {i.1} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
      intro a ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      obtain ⟨hj, hxj⟩ := mem_filter.mp hj
      exact mem_singleton.mpr (Classical.byContradiction fun hne ↦ h j (mem_filter.mpr ⟨hj, hne⟩) hxj)
    apply hmiss
    unfold special
    rw [he, card_singleton, ite_eq_left rfl]
    exact mem_union_left _ (mem_singleton_self _)
  choose f hf hf' using hex
  let v (x : A) : B := ⟨f x, hf x⟩
  have hinj : Function.Injective v := by
    intro x y h
    have he : f x = f y := congrArg (fun j : B ↦ (j : F × V)) h
    have hne : i ≠ f x :=
      fun e ↦ (mem_filter.mp (hf x)).2 (congrArg Prod.fst e.symm)
    obtain ⟨hx, hxi, -⟩ := mem_filter.mp x.2
    obtain ⟨hy, hyi, -⟩ := mem_filter.mp y.2
    exact Subtype.ext (card_le_one.mp (slice_intersection S g hne) _
      (mem_filter.mpr ⟨hx, hxi, hf' x⟩) _
      (mem_filter.mpr ⟨hy, hyi, he.symm ▸ hf' y⟩))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective v hinj

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.slice_intersection
#print axioms ExplicitRIP.Marking.mark_slice_lines
#print axioms ExplicitRIP.Marking.ordinary_candidate_le
