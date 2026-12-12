import PlanListsBase

/-! # Counting the missed contacts of a given physical line -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

variable (I : Supports F ι j E) (D₁ : List₁ F j E) (D₂ : List₂ F j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F)

set_option maxHeartbeats 1000000 in
/-- For fixed left line and fixed right colors, every missed heavy edge
has the same label. No restriction to active right lines is needed. -/
theorem misses_bound
    (hv : d.ListValid I g r σ a
      (fun w ↦ D₁ g r σ a w.1 w.2) (fun w ↦ D₂ g r σ a w.1 w.2))
    (s : FirstSeed j) (τ : SecondSeed j) (i : Lines F (m j E)) :
    ((d.misses I D₁ D₂ a s τ g r σ i).card : ℝ) ≤ slot E := by
  let x := d.firstColor a s i.1
  let y := d.colors.Z₂ τ i.1
  let tag : FirstColor j E → SecondColor j E → ListTag j E :=
    fun u v ↦ (s,τ,u,v)
  let z := fun u v ↦ leftLabel (a+g) (d.colors.matrix (x,y) + d.colors.matrix (u,v)) i.1 i.2
  unfold ListValid at hv
  have h := hv.right_colors tag z x y (d.misses I D₁ D₂ a s τ g r σ i)
  refine le_trans (Nat.cast_le.mpr (h ?_)) ?_
  · intro w hw
    obtain ⟨hm,hheavy,hfail⟩ := mem_edges.mp hw
    let b := d.label g r σ w.1
    have he : z b.1 b.2 = rightLabel (a+g)
        (d.colors.matrix (x,y) + d.colors.matrix b) w.1 w.2 :=
      (meet_label (a+g) d.colors.matrix (d.label a s τ) (d.label g r σ) i w).mp hm
    refine ⟨mem_univ _,not_and_or.mp hfail,b.1,b.2,mem_univ _,?_,?_⟩
    · rw [he]
      exact hheavy
    · exact (d.list_label g r σ a x y w).trans he.symm
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, Fintype.card_fin] using d.admissible.slot_budget

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.misses_bound
