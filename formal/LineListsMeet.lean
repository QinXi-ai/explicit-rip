import LineListsBoth

/-! # Missed heavy meetings and rectangular restrictions -/

open Finset

namespace ExplicitRIP.LineLists
noncomputable section

variable {V I C H : Type} [AddCommGroup V] [DecidableEq V] [DecidableEq C] [DecidableEq H]
variable {U : AddSubgroup V} {Γ : Finset (V × V)}
variable {eligible : I → Finset (V × V)} {heavy : I → C → H → Finset V}
variable {f : V → V} {B : C → V → V} {G : H → V → V} {R : ℕ}
variable {K₁ K₂ : ℝ} {J₁ : V × V → Finset C} {J₂ : V × V → C → Finset H}

/-- Either test can be enabled independently. On a block the colors
are fixed and each test depends only on the line on its own side. -/
abbrev passes {X : Type} (J₁ : X → Finset C) (J₂ : X → C → Finset H)
    (c : C) (h : H) (first second : Bool) (x : X) : Prop :=
  (first = true → c ∈ J₁ x) ∧ (second = true → h ∈ J₂ x c)

omit [DecidableEq C] [DecidableEq H] in
lemma fails_both {X : Type} (L₁ : X → Finset C) (L₂ : X → C → Finset H)
    (c : C) (h : H) (x : X) :
    ¬passes L₁ L₂ c h true true x ↔ c ∉ L₁ x ∨ h ∉ L₂ x c := by
  simp only [passes, forall_const, not_and_or]

lemma Valid.passes_shift (v : Valid U Γ eligible heavy f B G R K₁ K₂ J₁ J₂)
    (c : C) (h : H) (first second : Bool) (y p : V) {u : V} (hu : u ∈ U) :
    passes J₁ J₂ c h first second (y,p+u) ↔ passes J₁ J₂ c h first second (y,p) := by
  obtain ⟨h₁,h₂⟩ := v.shift y p hu
  simp only [passes, h₁, h₂]

/-- All present, eligible lines of one heavy label failing at least one test. -/
def missedAt (Γ E : Finset (V × V)) (D : Finset V) (g : V × V → V) (z : V)
    (J₁ : V × V → Finset C) (J₂ : V × V → C → Finset H) (c : C) (h : H) :=
  (fiberLines Γ E g z).filter fun x ↦ z ∈ D ∧ (c ∉ J₁ x ∨ h ∉ J₂ x c)

theorem Valid.missed_bound (v : Valid U Γ eligible heavy f B G R K₁ K₂ J₁ J₂)
    (i : I) (c : C) (h : H) (z : V) :
    (missedAt Γ (eligible i) (heavy i c h) (label f B G c h) z J₁ J₂ c h).card ≤ 2*(R-1) := by
  by_cases hz : z ∈ heavy i c h
  · let A := fiberLines Γ (eligible i) (label f B G c h) z
    have h₁ : (A.filter fun x ↦ c ∉ J₁ x).card < R := v.miss₁ i c h z hz
    have h₂ : (A.filter fun x ↦ h ∉ J₂ x c).card < R := v.miss₂ i c h z hz
    refine (card_le_card ?_).trans ((card_union_le
      (A.filter fun x ↦ c ∉ J₁ x) (A.filter fun x ↦ h ∉ J₂ x c)).trans (by omega))
    intro x hx
    obtain ⟨hx,_,hbad⟩ := mem_filter.mp hx
    exact mem_union.mpr (hbad.imp (fun ht ↦ mem_filter.mpr ⟨hx,ht⟩)
      (fun ht ↦ mem_filter.mpr ⟨hx,ht⟩))
  simp [missedAt, hz]

/-- The fixed left line specifies one tag and one label per right color
choice. A further restriction to any subset of the misses is allowed. -/
theorem Valid.miss_count (v : Valid U Γ eligible heavy f B G R K₁ K₂ J₁ J₂)
    {D : Type} [Fintype D] (tag : D → I) (z : D → V) (c : C) (h : H)
    (L : Finset (V × V))
    (hL : ∀ x ∈ L, x ∈ Γ ∧ (c ∉ J₁ x ∨ h ∉ J₂ x c) ∧
      ∃ d, x ∈ eligible (tag d) ∧ z d ∈ heavy (tag d) c h ∧ label f B G c h x = z d) :
    L.card ≤ Fintype.card D * (2*R) := by
  let A (d : D) := missedAt Γ (eligible (tag d)) (heavy (tag d) c h)
    (label f B G c h) (z d) J₁ J₂ c h
  have hsub : L ⊆ univ.biUnion A := by
    intro x hx
    obtain ⟨hΓ,hbad,d,he,hz,hmatch⟩ := hL x hx
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_inter.mpr ⟨hΓ,he⟩,hmatch⟩,hz,hbad⟩⟩
  rw [← card_univ (α := D)]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _
    fun d _ ↦ (v.missed_bound (tag d) c h (z d)).trans (by omega))

/-- For a pair of right colors this is the finite bound 2 H₁ H₂ R. -/
theorem Valid.right_colors [Fintype C] [Fintype H]
    (v : Valid U Γ eligible heavy f B G R K₁ K₂ J₁ J₂)
    (tag : C → H → I) (z : C → H → V) (c : C) (h : H) (L : Finset (V × V))
    (hL : ∀ x ∈ L, x ∈ Γ ∧ (c ∉ J₁ x ∨ h ∉ J₂ x c) ∧
      ∃ a b, x ∈ eligible (tag a b) ∧ z a b ∈ heavy (tag a b) c h ∧
        label f B G c h x = z a b) :
    L.card ≤ 2 * Fintype.card C * Fintype.card H * R := by
  refine (v.miss_count (Function.uncurry tag) (Function.uncurry z) c h L ?_).trans_eq ?_
  · intro x hx
    obtain ⟨hΓ,hbad,a,b,hrest⟩ := hL x hx
    exact ⟨hΓ,hbad,(a,b),hrest⟩
  rw [Fintype.card_prod]
  ring

section Rectangles
variable {X Y Z : Type} [DecidableEq Z]

/-- On a block of fixed colors and a fixed matched label, two
independent masks retain a Cartesian product. -/
theorem block_rectangle (A : Finset X) (D : Finset Y) (l : X → Z) (r : Y → Z) (z : Z)
    (P : X → Prop) (Q : Y → Prop) [DecidablePred P] [DecidablePred Q] :
    (((A ×ˢ D).filter fun xy ↦ l xy.1 = z ∧ r xy.2 = z).filter
      fun xy ↦ P xy.1 ∧ Q xy.2) =
    (A.filter fun x ↦ l x = z ∧ P x) ×ˢ (D.filter fun y ↦ r y = z ∧ Q y) := by
  rw [filter_product (fun x ↦ l x = z) (fun y ↦ r y = z), filter_product, filter_filter,
    filter_filter]

/-- Any combination of the two tests on either side has the required
rectangular form, also after changing the original supports A and D. -/
theorem tests_rectangle (A : Finset X) (D : Finset Y) (l : X → Z) (r : Y → Z) (z : Z)
    (L₁ : X → Finset C) (L₂ : X → C → Finset H)
    (R₁ : Y → Finset C) (R₂ : Y → C → Finset H)
    (c a : C) (h b : H) (s t u w : Bool) :
    (((A ×ˢ D).filter fun xy ↦ l xy.1 = z ∧ r xy.2 = z).filter
      fun xy ↦ passes L₁ L₂ a b s t xy.1 ∧ passes R₁ R₂ c h u w xy.2) =
    (A.filter fun x ↦ l x = z ∧ passes L₁ L₂ a b s t x) ×ˢ
      (D.filter fun y ↦ r y = z ∧ passes R₁ R₂ c h u w y) :=
  block_rectangle A D l r z (passes L₁ L₂ a b s t) (passes R₁ R₂ c h u w)

end Rectangles
end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.Valid.right_colors
#print axioms ExplicitRIP.LineLists.tests_rectangle

