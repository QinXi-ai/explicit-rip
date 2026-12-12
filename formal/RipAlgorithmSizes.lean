import RipAlgorithmShape
import RipAlgorithmSupport
import RipBudgetsBase

/-! # Prescribed dimensions with an executable selection of all integer sizes -/

open Filter ExplicitRIP.Slope

namespace ExplicitRIP.RipSize.Algorithm

def multiplier := samplerM₂ 4459

variable {D : ℕ} {C : ℝ}

theorem prescribed_rows (h : BaseFamily D C) (hD : 0 < D) (hC : 0 ≤ C) :
    ∀ᶠ M : ℕ in atTop, Result C M (columns D M) := by
  filter_upwards [eventually_base h hD] with M hM
  obtain ⟨hf,hb⟩ := hM
  obtain ⟨hu,hs⟩ := row_shape hf
  exact hs.result hC (hb.expand_rows hC _ hu)

theorem prescribed_columns (h : BaseFamily D C) (hD : 0 < D) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, IsSquare (rows D n) ∧ Result C (rows D n) n := by
  filter_upwards [eventually_base h hD] with n hn
  obtain ⟨hf,hb⟩ := hn
  obtain ⟨hu,hq,hs⟩ := col_shape hf
  obtain ⟨A,hA⟩ := hb.expand_cols _ hu
  refine ⟨hq, hs.result hC ⟨A,hA.mono le_rfl ?_⟩⟩
  exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)

/-- Evaluate the same support size using the integer algorithm. -/
theorem matrix {M n : ℕ} (h : Result C M n) :
    ∃ Ψ : Fin M → Fin n → ℂ, FlatRIP Ψ (support M)
      (8 * (2*C+1) * Real.log (M : ℝ)^(-1/224 : ℝ)) := by
  rw [support_eq]; exact h.matrix

/-- Explicit sizes require no threshold or constant as input. -/
theorem of_assembly
    (h : ∀ (c : ℝ), 0 < c → ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, Sources c j E → Assembled c j E) :
    ∃ C : ℝ, 0 < C ∧ (∀ᶠ M : ℕ in atTop, Result C M (columns multiplier M)) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧ Result C (rows multiplier n) n) := by
  obtain ⟨C,hC,hb⟩ := base_of_assembly h
  exact ⟨C,hC,prescribed_rows hb (samplerM₂_pos _) hC.le,
    prescribed_columns hb (samplerM₂_pos _) hC.le⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.prescribed_rows
#print axioms ExplicitRIP.RipSize.Algorithm.prescribed_columns
#print axioms ExplicitRIP.RipSize.Algorithm.matrix
#print axioms ExplicitRIP.RipSize.Algorithm.of_assembly
