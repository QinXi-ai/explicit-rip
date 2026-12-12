import LineListsPeel
import LineListsCost
import LineListsProjection

/-! # One deletion order for all tags and all second colors -/

open Finset

namespace ExplicitRIP.LineLists
noncomputable section

variable {V I C H : Type} [AddCommGroup V] [DecidableEq V] [Fintype I]
variable {U : AddSubgroup V} [Fintype U] {Γ : Finset (V × V)}
variable {eligible : I → Finset (V × V)} {heavy : I → C → H → Finset V}
variable {f : V → V} {B : C → V → V} {G : H → V → V} {R M : ℕ}

/-- Present eligible lines realizing a specified label. -/
def fiberLines (Γ E : Finset (V × V)) (g : V × V → V) (z : V) :=
  (Γ ∩ E).filter fun x ↦ g x = z

/-- The projected list for a pair of colors on the current set of units. -/
def stepLists (U : AddSubgroup V) [Fintype U] (Γ : Finset (V × V))
    (eligible : I → Finset (V × V)) (heavy : I → C → H → Finset V)
    (f : V → V) (B : C → V → V) (G : H → V → V) (R : ℕ)
    (S : Finset (V × V)) (c : C) (h : H) :=
  aggregate U (fun i ↦ remaining U (Γ ∩ eligible i) S)
    (label f B G c h) (fun i ↦ heavy i c h) R

theorem stepLists_card (hM : ∀ i c h, (heavy i c h).card ≤ M) (hR : 0 < R)
    (S : Finset (V × V)) (c : C) (h : H) :
    (stepLists U Γ eligible heavy f B G R S c h).card ≤ listCost I U M R S.card :=
  aggregate_card _ _ _ _ (fun i ↦ hM i c h) hR (fun _ ↦ remaining_card _ _ _)

/-- Translating by the offset of a line sends its kept value to
the label at the representative of the whole unit. -/
theorem representative_hit {S : Finset (V × V)} {i : I} {c : C} {h : H} {z : V}
    (hz : z ∈ heavy i c h)
    (hcount : R ≤ ((fiberLines Γ (eligible i) (label f B G c h) z).filter
      fun x ↦ unitRep U x ∈ S).card)
    {x : V × V} (hx : x ∈ fiberLines Γ (eligible i) (label f B G c h) z) :
    label f B G c h (unitRep U x) ∈ stepLists U Γ eligible heavy f B G R S c h := by
  rw [label_rep, (mem_filter.mp hx).2]
  unfold stepLists
  refine mem_aggregate (i := i) hz ?_ (rep_diff U x)
  unfold fiberLines at hcount
  simp only [remaining, filter_filter] at hcount ⊢
  simpa only [and_comm] using hcount

variable [Fintype C] {budget : ℕ → ℝ} {K : ℝ}

theorem stepLists_cost (hM : ∀ i c h, (heavy i c h).card ≤ M) (hR : 0 < R)
    (hfit : Fits C I U M R budget) (S : Finset (V × V)) (h : H) :
    (↑(∑ c, (stepLists U Γ eligible heavy f B G R S c h).card) : ℝ) ≤ budget S.card := by
  refine le_trans ?_ (hfit S.card)
  apply Nat.cast_le.mpr
  rw [← card_univ (α := C), ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun c _ ↦ stepLists_card hM hR S c h

private structure Demand (heavy : I → C → H → Finset V) where
  i : I
  c : C
  h : H
  z : V
  hz : z ∈ heavy i c h

variable [Fintype H] [DecidableEq C]

/-- The first list is simultaneously valid for every tag and every
second color. Its values on absent lines are fixed by the same units. -/
theorem one_list (Γ : Finset (V × V)) (eligible : I → Finset (V × V))
    (heavy : I → C → H → Finset V) (f : V → V) (B : C → V → V) (G : H → V → V)
    (hM : ∀ i c h, (heavy i c h).card ≤ M) (hR : 0 < R)
    (hfit : Fits C I U M R budget) (hB : Projection B budget K) (hK : 0 ≤ K) :
    ∃ J : V × V → Finset C,
      (∀ x, ((J x).card : ℝ) ≤ Fintype.card H * K) ∧
      (∀ x y, unitRep U x = unitRep U y → J x = J y) ∧
      (∀ x, unitRep U x ∉ Γ.image (unitRep U) → J x = ∅) ∧
      ∀ i c h z, z ∈ heavy i c h →
        ((fiberLines Γ (eligible i) (label f B G c h) z).filter fun x ↦ c ∉ J x).card < R := by
  let T (a : Demand heavy) := fiberLines Γ (eligible a.i) (label f B G a.c a.h) a.z
  let S₀ := Γ.image (unitRep U)
  have hcover (a : Demand heavy) (x : V × V) (hx : x ∈ T a) : unitRep U x ∈ S₀ :=
    mem_image_of_mem _ (mem_inter.mp (mem_filter.mp hx).1).1
  have hstep (S : Finset (V × V)) (_ : S ⊆ S₀) (hS : S.Nonempty) :
      ∃ r ∈ S, ∃ D : Finset C, (D.card : ℝ) ≤ Fintype.card H * K ∧
        ∀ a : Demand heavy, R ≤ ((T a).filter fun x ↦ unitRep U x ∈ S).card →
          ∀ x ∈ T a, unitRep U x = r → a.c ∈ D := by
    let D := stepLists U Γ eligible heavy f B G R S
    obtain ⟨r,hr,hsmall⟩ := hB.small_suggestions f G S hS D (stepLists_cost hM hR hfit S)
    refine ⟨r,hr,suggestions f B G D r,hsmall,?_⟩
    intro a hcount x hx he
    rw [← he]
    exact mem_suggestions (representative_hit a.hz hcount hx)
  obtain ⟨J,hsize,hempty,hmiss⟩ :=
    peel (unitRep U) T Demand.c S₀ hcover hR (mul_nonneg (Nat.cast_nonneg _) hK) hstep
  exact ⟨fun x ↦ J (unitRep U x), fun _ ↦ hsize _, fun _ _ he ↦ congrArg J he,
    fun _ he ↦ hempty _ he, fun i c h z hz ↦ hmiss ⟨i,c,h,z,hz⟩⟩

end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.stepLists_cost
#print axioms ExplicitRIP.LineLists.representative_hit
#print axioms ExplicitRIP.LineLists.one_list

