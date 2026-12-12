import LineListsBase

/-!
# Deleting whole units

For each demand a, the finite set T a contains the relevant objects
and color a is the required entry. If at least R objects of a demand
remain, every removed unit meeting it must record its color.
-/

open Finset

namespace ExplicitRIP.LineLists

/-- Lists for whole units, with a simultaneous strict bound on misses
for every demand. No enumeration of the demands is required. -/
theorem peel {L X C A : Type} [DecidableEq X] [DecidableEq C]
    (key : L → X) (T : A → Finset L) (color : A → C) (S₀ : Finset X)
    (hcover : ∀ a, ∀ x ∈ T a, key x ∈ S₀)
    {R : ℕ} {K : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hstep : ∀ S ⊆ S₀, S.Nonempty → ∃ r ∈ S, ∃ D : Finset C, (D.card : ℝ) ≤ K ∧
      ∀ a, R ≤ ((T a).filter fun x ↦ key x ∈ S).card →
        ∀ x ∈ T a, key x = r → color a ∈ D) :
    ∃ J : X → Finset C, (∀ r, ((J r).card : ℝ) ≤ K) ∧ (∀ r ∉ S₀, J r = ∅) ∧
      ∀ a, ((T a).filter fun x ↦ color a ∉ J (key x)).card < R := by
  have core (S : Finset X) (hS : S ⊆ S₀) :
      ∃ J : X → Finset C, (∀ r, ((J r).card : ℝ) ≤ K) ∧ (∀ r ∉ S, J r = ∅) ∧
        ∀ a, (((T a).filter fun x ↦ key x ∈ S).filter fun x ↦ color a ∉ J (key x)).card < R := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨r,hr,D,hD,hgood⟩ := hstep S hS hs
        obtain ⟨J,hJ,hempty,hmiss⟩ := ih (S.erase r) (erase_ssubset hr) ((erase_subset _ _).trans hS)
        refine ⟨fun t ↦ if t = r then D else J t, ?_, ?_, ?_⟩
        · intro t
          dsimp only
          split
          · exact hD
          · exact hJ t
        · intro t ht
          have hne : t ≠ r := fun he ↦ ht (he.symm ▸ hr)
          simp only [ite_eq_right hne]
          exact hempty t (fun h ↦ ht (mem_erase.mp h).2)
        · intro a
          by_cases hcount : R ≤ ((T a).filter fun x ↦ key x ∈ S).card
          · refine lt_of_le_of_lt (card_le_card ?_) (hmiss a)
            intro x hx
            obtain ⟨hx',hbad⟩ := mem_filter.mp hx
            obtain ⟨ht,hact⟩ := mem_filter.mp hx'
            have hne : key x ≠ r := by
              intro he
              simp only [ite_eq_left he] at hbad
              exact hbad (hgood a hcount x ht he)
            simp only [ite_eq_right hne] at hbad
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht, mem_erase.mpr ⟨hne,hact⟩⟩,hbad⟩
          exact lt_of_le_of_lt (card_filter_le _ _) (lt_of_not_ge hcount)
      · rw [not_nonempty_iff_eq_empty.mp hs]
        refine ⟨fun _ ↦ ∅, fun _ ↦ by simpa using hK, fun _ _ ↦ rfl, ?_⟩
        intro a
        simpa using hR
  obtain ⟨J,hJ,he,hm⟩ := core S₀ (Subset.refl _)
  refine ⟨J,hJ,he,fun a ↦ ?_⟩
  have hall : (T a).filter (fun x ↦ key x ∈ S₀) = T a := filter_true_of_mem (hcover a)
  simpa only [hall] using hm a

end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.peel

