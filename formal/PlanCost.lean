import PlanData

/-! # Total cost of missed meetings in one fixed plane -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

variable {I : Supports F ι j E} {D₁ : List₁ F j E} {D₂ : List₂ F j E}
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F) (s : FirstSeed j) (τ : SecondSeed j)

def price (I : Supports F ι j E) (D₁ : List₁ F j E) (D₂ : List₂ F j E)
    (g : F) (r : FirstSeed j) (σ : SecondSeed j)
    (a : F) (s : FirstSeed j) (τ : SecondSeed j) :=
  missedCost (T E) (slot E) (d.misses I D₁ D₂ a s τ g r σ)
    (lineSupport (a + g) (I a s τ))

lemma price_nonneg (w : Lines F (m j E)) :
    0 ≤ d.price I D₁ D₂ g r σ a s τ w := by
  have hr : 0 ≤ lineRate (T E : ℝ) := by unfold lineRate; positivity
  have hl := slot_pos E
  unfold price missedCost
  have h := Assembly.mass_nonneg (d.misses I D₁ D₂ a s τ g r σ)
    (m:=fun i ↦ countLine (lineSupport (a+g) (I a s τ) i))
    (fun i ↦ by unfold countLine; positivity) w
  positivity

lemma price_sum (hI : Small I) (h : d.GoodLists I D₁ D₂) (ha : a ∈ d.targets g) :
    ∑ w, d.price I D₁ D₂ g r σ a s τ w ≤
      slot E ^ 2 * lineRate (T E : ℝ) * baseK E / q E := by
  have hr : 0 ≤ lineRate (T E : ℝ) := by unfold lineRate; positivity
  have hc : ∑ i, countLine (lineSupport (a+g) (I a s τ) i) ≤ (baseK E:ℝ) := by
    rw [countLine_sum]
    exact Nat.cast_le.mpr (hI _ _ _)
  have hm := Assembly.miss_budget (m:=fun i ↦ countLine (lineSupport (a+g) (I a s τ) i))
    (fun i ↦ by unfold countLine; positivity) (slot_pos E).le hr (q_pos E).le
    (h.size g r σ a ha s τ) hc
  unfold price missedCost
  rw [d.admissible.V_card d.hF]
  exact hm

lemma cost_nonneg (I : Supports F ι j E) (D₁ : List₁ F j E) (D₂ : List₂ F j E)
    (y : V F (m j E)) (p : F × V F (m j E)) :
    0 ≤ d.cost I D₁ D₂ g r σ y p :=
  sum_nonneg fun s _ ↦ sum_nonneg fun τ _ ↦ d.price_nonneg g r σ p.1 s τ (y,p.2)

lemma price_le_cost (y p : V F (m j E)) :
    d.price I D₁ D₂ g r σ a s τ (y,p) ≤ d.cost I D₁ D₂ g r σ y (a,p) := by
  have hp := fun u v ↦ d.price_nonneg (I:=I) (D₁:=D₁) (D₂:=D₂) g r σ a u v (y,p)
  exact (single_le_sum (fun v _ ↦ hp s v) (mem_univ τ)).trans
    (single_le_sum (fun u _ ↦ sum_nonneg fun v _ ↦ hp u v) (mem_univ s))

lemma price_plane (hI : Small I) (h : d.GoodLists I D₁ D₂) (ha : a ∈ d.targets g)
    (y : V F (m j E)) :
    ∑ p, d.price I D₁ D₂ g r σ a s τ (y,p) ≤
      slot E ^ 2 * lineRate (T E : ℝ) * baseK E / q E := by
  have hm := d.price_sum g r σ a s τ hI h ha
  rw [Fintype.sum_prod_type] at hm
  exact le_trans (single_le_sum (fun y _ ↦ sum_nonneg fun p _ ↦
    d.price_nonneg g r σ a s τ (y,p)) (mem_univ y)) hm

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.price_sum
#print axioms ExplicitRIP.RipSize.Data.price_le_cost
#print axioms ExplicitRIP.RipSize.Data.price_plane
