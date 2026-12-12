import TracePencilRate

/-!
# Heavy labels and representatives of right-line cosets

A line is a pair (y,p). Its representative has the same first
coordinate and a chosen representative of p modulo U as its second.
The choice is common to every tag and every stage of deletion.
-/

open Finset

namespace ExplicitRIP.LineLists
noncomputable section

section Heavy
variable {X Y V : Type} [DecidableEq V]

/-- Labels on one side whose fibers exceed the cutoff. -/
def frequent (A : Finset X) (f : X → V) (τ : ℝ) :=
  (A.image f).filter fun z ↦ τ < ((A.filter fun x ↦ f x = z).card : ℝ)

/-- Heavy labels are selected before any lines are removed. -/
def heavyLabels (A : Finset X) (B : Finset Y) (f : X → V) (g : Y → V) (τ : ℝ) :=
  frequent A f τ ∪ frequent B g τ

lemma mem_frequent {A : Finset X} {f : X → V} {τ : ℝ} (hτ : 0 ≤ τ) {z : V} :
    z ∈ frequent A f τ ↔ τ < ((A.filter fun x ↦ f x = z).card : ℝ) := by
  refine ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp (hτ.trans_lt h))
  exact mem_image.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

theorem mem_heavyLabels {A : Finset X} {B : Finset Y} {f : X → V} {g : Y → V}
    {τ : ℝ} (hτ : 0 ≤ τ) {z : V} :
    z ∈ heavyLabels A B f g τ ↔
      τ < ((A.filter fun x ↦ f x = z).card : ℝ) ∨
      τ < ((B.filter fun y ↦ g y = z).card : ℝ) := by
  rw [heavyLabels, mem_union, mem_frequent hτ, mem_frequent hτ]

lemma frequent_card (A : Finset X) (f : X → V) {τ : ℝ} (hτ : 0 < τ) :
    ((frequent A f τ).card : ℝ) ≤ (A.card : ℝ)/τ := by
  apply (le_div_iff₀ hτ).mpr
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun z hz ↦ (mem_filter.mp hz).2.le).trans ?_
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  exact Nat.cast_le.mpr (card_filter_le _ _)

/-- The two supports can be taken from different types of columns. -/
theorem heavy_count (A : Finset X) (B : Finset Y) (f : X → V) (g : Y → V)
    {k τ : ℝ} (hτ : 0 < τ) (hA : (A.card : ℝ) ≤ k) (hB : (B.card : ℝ) ≤ k) :
    ((heavyLabels A B f g τ).card : ℝ) ≤ 2*k/τ := by
  unfold heavyLabels
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add, two_mul, add_div]
  exact add_le_add ((frequent_card A f hτ).trans (div_le_div_of_nonneg_right hA hτ.le))
    ((frequent_card B g hτ).trans (div_le_div_of_nonneg_right hB hτ.le))

end Heavy

variable {V : Type} [AddCommGroup V]

/-- The same representative is used even for absent lines in a present unit. -/
def unitRep (U : AddSubgroup V) (x : V × V) : V × V :=
  (x.1, Quotient.out (x.2 : V ⧸ U))

@[simp] lemma unitRep_fst (U : AddSubgroup V) (x : V × V) : (unitRep U x).1 = x.1 := rfl

lemma rep_diff (U : AddSubgroup V) (x : V × V) : (unitRep U x).2 - x.2 ∈ U := by
  rw [sub_eq_neg_add]
  apply QuotientAddGroup.eq.mp
  exact (QuotientAddGroup.out_eq' (x.2 : V ⧸ U)).symm

lemma unitRep_eq_iff (U : AddSubgroup V) (x y : V × V) :
    unitRep U x = unitRep U y ↔ x.1 = y.1 ∧ y.2 - x.2 ∈ U := by
  rw [sub_eq_neg_add, ← QuotientAddGroup.eq]
  constructor
  · intro h
    have hp : (unitRep U x).2 = (unitRep U y).2 := congrArg Prod.snd h
    have hfst := congrArg Prod.fst h
    refine ⟨hfst, ?_⟩
    rw [← QuotientAddGroup.out_eq' (x.2 : V ⧸ U), ← QuotientAddGroup.out_eq' (y.2 : V ⧸ U)]
    exact congrArg (fun p : V ↦ (p : V ⧸ U)) hp
  · rintro ⟨hy,hp⟩
    exact Prod.ext hy (congrArg Quotient.out hp)

@[simp] lemma unitRep_add (U : AddSubgroup V) (y p : V) {u : V} (hu : u ∈ U) :
    unitRep U (y,p+u) = unitRep U (y,p) := by
  apply Eq.symm
  exact (unitRep_eq_iff _ _ _).mpr ⟨rfl, by simpa using hu⟩

variable [DecidableEq V]

/-- Present lines in the still active units S. -/
def remaining (U : AddSubgroup V) (Γ S : Finset (V × V)) :=
  Γ.filter fun x ↦ unitRep U x ∈ S

/-- Recover a line from its representative and one offset in U. -/
theorem remaining_card (U : AddSubgroup V) [Fintype U] (Γ S : Finset (V × V)) :
    (remaining U Γ S).card ≤ S.card * Fintype.card U := by
  let code (x : V × V) : (V × V) × U := (unitRep U x, ⟨_, rep_diff U x⟩)
  have hmap : Set.MapsTo code ↑(remaining U Γ S) ↑(S ×ˢ (univ : Finset U)) :=
    fun x hx ↦ mem_product.mpr ⟨(mem_filter.mp hx).2, mem_univ _⟩
  have hinj : Function.Injective code := by
    intro x y hxy
    have he : unitRep U x = unitRep U y := congrArg Prod.fst hxy
    have hd : (unitRep U x).2 - x.2 = (unitRep U y).2 - y.2 :=
      congrArg (fun z ↦ (z.2 : V)) hxy
    rw [he] at hd
    have hfst := congrArg Prod.fst he
    exact Prod.ext hfst (sub_right_inj.mp hd)
  simpa only [card_product, card_univ] using card_le_card_of_injOn code hmap hinj.injOn

end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.heavy_count
#print axioms ExplicitRIP.LineLists.unitRep_eq_iff
#print axioms ExplicitRIP.LineLists.remaining_card

