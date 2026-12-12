import PlanCost
import PlanLists
import PlanCandidate

/-! # Constructing all support-dependent data with the frame held fixed -/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

variable {I : Supports F ι j E} {D₁ : List₁ F j E} {D₂ : List₂ F j E}
variable (g : F) (r : FirstSeed j) (σ : SecondSeed j) (a : F) (s : FirstSeed j) (τ : SecondSeed j)

lemma cost_sum (hI : Small I) (h : d.GoodLists I D₁ D₂) (y : V F (m j E)) :
    ∑ a ∈ d.targets g, ∑ p, d.cost I D₁ D₂ g r σ y (a,p) < δ E := by
  let B := slot E ^ 2 * lineRate (T E : ℝ) * baseK E / q E
  have hB : 0 ≤ B := by unfold B lineRate slot; positivity
  have hc (a : F) (ha : a ∈ d.targets g) :
      ∑ p, d.cost I D₁ D₂ g r σ y (a,p) ≤ (K j:ℝ) * (L j * B) := by
    change (∑ p, ∑ s, ∑ τ, d.price I D₁ D₂ g r σ a s τ (y,p)) ≤ _
    rw [sum_comm]
    refine le_trans (b:=∑ _ : FirstSeed j, ∑ _ : SecondSeed j, B) ?_ ?_
    · refine sum_le_sum fun s _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun τ _ ↦ d.price_plane g r σ a s τ hI h ha y
    · simp [FirstSeed,SecondSeed]
  refine lt_of_le_of_lt (sum_le_sum (s:=d.targets g)
    (g:=fun _ ↦ (K j:ℝ) * (L j * B)) hc) ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : ((d.targets g).card:ℝ) ≤ Q j := Nat.cast_le.mpr ((card_le_univ _).trans_eq d.hF)
  have hn := mul_nonneg (Nat.cast_nonneg (K j)) (mul_nonneg (Nat.cast_nonneg (L j)) hB)
  calc
    _ ≤ (Q j:ℝ) * ((K j:ℝ) * (L j * B)) := mul_le_mul_of_nonneg_right ht hn
    _ = (G j:ℝ) * slot E ^ 2 * lineRate (T E : ℝ) * baseK E / q E := by
      unfold G B
      push_cast
      ring
    _ < δ E := by
      have ha := d.admissible
      revert ha
      exact @Admissible.line_budget j E

theorem plan_exists (I : Supports F ι j E) (hI : Small I) : Nonempty (d.Plan I) := by
  obtain ⟨C,Spt,hc⟩ := d.covers I hI
  obtain ⟨D₁,D₂,hD⟩ := d.goodLists I hI
  refine ⟨C,Spt,D₁,D₂,hc,hD, fun g r σ y ↦ Classical.choice ?_⟩
  refine marks_exist (d.admissible.coordinates F) (b_pos j) (R₀_pos j E)
    (hc.small g r σ y) (δ_pos E) (fun a _ p ↦ d.cost_nonneg g r σ I D₁ D₂ y (a,p))
    (d.cost_sum g r σ hI hD y) ?_
  intro a _
  rw [d.admissible.dir_size d.hF]
  exact R₀_lt_bound (Nat.sub_lt (R₀_pos _ _) (by decide))

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.cost_sum
#print axioms ExplicitRIP.RipSize.Data.plan_exists
