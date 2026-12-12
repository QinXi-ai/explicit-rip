import PlanCost

/-! # Simultaneous bounds for the costs of missed edges on both retained inputs -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Marking
open scoped Classical

namespace ExplicitRIP.RipSize.Data.Plan
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} {d : Data F ι c j E}
variable {I : Supports F ι j E} (P : d.Plan I) (f : Inputs F ι j E)
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F)

/-- Any further restriction that avoids the marked direction is safe.
Use the second coordinates of the remaining slice points as the witness,
independently of both identity indices and all left seeds. -/
theorem safe_keep (ha : a ∈ d.targets g) (s : FirstSeed j) (τ : SecondSeed j)
    (A : V F (m j E) → Plane F (m j E) → Prop)
    (hA : ∀ y x, A y x → a ∉ (P.M g r σ y).first x) :
    Safe (a+g) (T E : ℝ) (slot E) (δ E) (I a s τ)
      (d.misses I P.D₁ P.D₂ a s τ g r σ) (keep A (P.reduced f g r σ)) := by
  let B := fun w : Lines F (m j E) ↦ (P.Spt g r σ w.1).filter fun x ↦
    onSlice g (a,w.2) x ∧ a ∉ (P.M g r σ w.1).first x
  refine ⟨P.good.size g r σ a ha s τ,fun w ↦ (B w).image Prod.snd,?_,?_⟩
  · intro w z hz l
    unfold keep
    split
    · next h =>
      apply P.reduced_supported f g r σ
      intro hx
      have hm : atLine g a w.2 z ∈ B w :=
        mem_filter.mpr ⟨hx,rfl,hA w.1 (atLine g a w.2 z) h⟩
      exact hz (mem_image_of_mem Prod.snd hm)
    · rfl
  · intro w
    have hc := (P.M g r σ w.1).hcost a ha w.2
    have hp := d.price_le_cost (I:=I) (D₁:=P.D₁) (D₂:=P.D₂) g r σ a s τ w.1 w.2
    exact (mul_le_mul hp (Nat.cast_le.mpr (card_image_le (s:=B w) (f:=Prod.snd)))
      (Nat.cast_nonneg _) (d.cost_nonneg g r σ I P.D₁ P.D₂ w.1 (a,w.2))).trans hc.le

theorem safeZ (ha : a ∈ d.targets g) (s : FirstSeed j) (τ : SecondSeed j) :
    Safe (a+g) (T E : ℝ) (slot E) (δ E) (I a s τ)
      (d.misses I P.D₁ P.D₂ a s τ g r σ) (P.selZ f g a r σ) :=
  P.safe_keep f g r σ a ha s τ (Frame.mixedKeep (P.M g) (P.C g) a r σ)
    (fun _ _ h hf ↦ h.1 (mem_union_right _ hf))

theorem safeO (ha : a ∈ d.targets g) (s : FirstSeed j) (τ : SecondSeed j) :
    Safe (a+g) (T E : ℝ) (slot E) (δ E) (I a s τ)
      (d.misses I P.D₁ P.D₂ a s τ g r σ) (P.selO f g a r σ) :=
  P.safe_keep f g r σ a ha s τ (Frame.ordinaryKeep (P.M g) (P.C g) a r σ)
    (fun _ _ h hf ↦ h.1 (mem_union_right _ hf))

end
end ExplicitRIP.RipSize.Data.Plan

#print axioms ExplicitRIP.RipSize.Data.Plan.safe_keep
#print axioms ExplicitRIP.RipSize.Data.Plan.safeZ
#print axioms ExplicitRIP.RipSize.Data.Plan.safeO
