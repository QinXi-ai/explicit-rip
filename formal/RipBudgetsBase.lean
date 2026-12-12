import RipBudgets
import RipBudgetsTotal
import RipSizes

/-! # From an assembled matrix estimate to both prescribed-dimension statements -/

open Filter ExplicitRIP.Slope

namespace ExplicitRIP.RipSize
noncomputable section

/-- The remaining estimate on the actual base matrix, with the assembled
coefficient on its right hand side. -/
def Assembled (c : ℝ) (j E : ℕ) : Prop :=
  ∃ Ψ : Fin (2^rowBits j E) → Fin (2^colBits j E) → ℂ,
    FlatRIP Ψ (baseK E) (assemblyBudget c j)

lemma Assembled.baseAt {c : ℝ} {j E : ℕ} (a : Assembled c j E) (hc : 0 ≤ c) :
    BaseAt (assemblyConst c) j E := by
  obtain ⟨Ψ,hΨ⟩ := a
  exact ⟨Ψ,hΨ.mono le_rfl (total_budget hc j)⟩

theorem base_of_assembly
    (h : ∀ (c : ℝ), 0 < c → ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, Sources c j E → Assembled c j E) :
    ∃ C : ℝ, 0 < C ∧ BaseFamily (samplerM₂ 4459) C := by
  obtain ⟨c,hc,hs⟩ := eventual_sources
  refine ⟨assemblyConst c, assemblyConst_pos hc.le, ?_⟩
  filter_upwards [hs, h c hc] with j hj ha E hE hd
  exact (ha E (hj E hE hd)).baseAt hc.le

/-- A common constant suffices for both choices of the prescribed dimension. -/
theorem sizes_of_assembly
    (h : ∀ (c : ℝ), 0 < c → ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, Sources c j E → Assembled c j E) :
    ∃ C : ℝ, 0 < C ∧ (∀ᶠ M : ℕ in atTop, ∃ n : ℕ, Result C M n) ∧
      (∀ᶠ n : ℕ in atTop, ∃ M : ℕ, IsSquare M ∧ Result C M n) := by
  obtain ⟨C,hC,hb⟩ := base_of_assembly h
  exact ⟨C,hC,hb.prescribed_rows (samplerM₂_pos _) hC.le,
    hb.prescribed_columns (samplerM₂_pos _) hC.le⟩

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.base_of_assembly
#print axioms ExplicitRIP.RipSize.sizes_of_assembly
