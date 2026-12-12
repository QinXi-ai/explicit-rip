import RipBudgetsMixed
import RipBudgetsOrdinary

/-! # The final scalar estimate for the base matrix -/

open Filter Real ExplicitRIP.SignList ExplicitRIP.Assembly ExplicitRIP.Frame

namespace ExplicitRIP.RipSize
noncomputable section

def assemblyBudget (c : ℝ) (j : ℕ) :=
  gramCost j + special c j + Q j * ordinary c j + 32/(4 : ℝ)^j

def assemblyConst (c : ℝ) : ℝ :=
  4/3*256 + specialConst c + ordinaryConst c + 32

lemma assemblyConst_pos {c : ℝ} (hc : 0 ≤ c) : 0 < assemblyConst c := by
  unfold assemblyConst specialConst ordinaryConst
  positivity

/-- Uniform in the level j, with no asymptotic remainder. -/
theorem total_budget {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    assemblyBudget c j ≤ assemblyConst c / (4 : ℝ)^j := by
  rw [assemblyBudget, gram_exact, assemblyConst, add_div, add_div, add_div]
  exact add_le_add (add_le_add (add_le_add le_rfl (special_budget hc j))
    (ordinary_budget hc j)) le_rfl

theorem eventual_total {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      let J := batch j
      let F := 8 / √(h j : ℝ)
      let ℓ := 1 + (Nat.clog 2 (L j) : ℝ)
      let Mix := mixedCost (listBound (K j)) (c / J) (2*(b j : ℝ)+2) J (Q j)
      let Ord := ordinaryFactor (h j) ℓ (rF j) (NF j) (c / (J : ℝ)^3 * L j)
      4/3 * (256 * √((mF j : ℝ)/NF j)) +
        F * (2 + 2*√2*√(2*(b j : ℝ)) + 2*√2*√Mix) + Q j * Ord + 32/(4 : ℝ)^j ≤
        C/(4 : ℝ)^j :=
  ⟨assemblyConst c, assemblyConst_pos hc.le, Eventually.of_forall (total_budget hc.le)⟩

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.total_budget
#print axioms ExplicitRIP.RipSize.eventual_total
