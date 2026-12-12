import RipExpand
import RipLog

/-! # Prescribing the number of rows or columns

Both conclusions follow from the same uniform family of base estimates.
All constants in the output are explicit. In the second statement the row
count is a square, and n ≤ M² ensures that M tends to infinity with n.
-/

open Real Filter

namespace ExplicitRIP.RipSize
noncomputable section

/-- The quantitative conclusion with a common constant for both choices. -/
structure Result (C : ℝ) (M n : ℕ) : Prop where
  positive : 0 < M
  growth : n ≤ M^2
  lower : log (M : ℝ)^(1/16 : ℝ) / (2 : ℝ)^32 ≤ (n : ℝ)/M
  upper : (n : ℝ)/M ≤ 2 * log (M : ℝ)^(1/16 : ℝ)
  matrix : ∃ Ψ : Fin M → Fin n → ℂ, FlatRIP Ψ (targetK M)
    (8 * (2*C+1) * log (M : ℝ)^(-1/224 : ℝ))

variable {D j E M n : ℕ} {C : ℝ}

theorem Shape.result (h : Shape j E M n) (hC : 0 ≤ C)
    (hA : ∃ A : Fin M → Fin n → ℂ, FlatRIP A (baseK E) ((2*C+1)/(4 : ℝ)^j)) :
    Result C M n := by
  refine ⟨by exact_mod_cast h.pos, h.growth, ?_, ?_, ?_⟩
  · have h' : (M : ℝ) * 2^(28*j) ≤ 4*n := by exact_mod_cast h.left
    rw [div_le_div_iff₀ (by positivity) h.pos]
    linarith only [mul_le_mul_of_nonneg_right h.sixteenth_upper h.pos.le, h']
  · have h' : (n : ℝ) ≤ M * (2 : ℝ)^(28*j) := by exact_mod_cast h.right
    rw [div_le_iff₀ h.pos, mul_comm]
    exact h'.trans (mul_le_mul_of_nonneg_left h.sixteenth_lower h.pos.le)
  · obtain ⟨A,hA⟩ := hA
    exact ⟨A, hA.mono h.sparsity (h.decay (by positivity))⟩

/-- Every sufficiently large row count can be prescribed. -/
theorem BaseFamily.prescribed_rows (h : BaseFamily D C) (hD : 0 < D) (hC : 0 ≤ C) :
    ∀ᶠ M : ℕ in atTop, ∃ n : ℕ, Result C M n := by
  filter_upwards [h.fit hD] with M hm
  obtain ⟨j,E,hf,hb⟩ := hm
  obtain ⟨u,hu,hs⟩ := hf.row_shape
  exact ⟨_, hs.result hC (hb.expand_rows hC u hu)⟩

/-- Every sufficiently large column count can be prescribed while the
number of rows is a perfect square. -/
theorem BaseFamily.prescribed_columns (h : BaseFamily D C) (hD : 0 < D) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, IsSquare M ∧ Result C M n := by
  filter_upwards [h.fit hD] with n hn
  obtain ⟨j,E,hf,hb⟩ := hn
  obtain ⟨u,hu,hq,hs⟩ := hf.col_shape
  obtain ⟨A,hA⟩ := hb.expand_cols u hu
  refine ⟨_, hq, hs.result hC ⟨A,hA.mono le_rfl ?_⟩⟩
  exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.BaseFamily.prescribed_rows
#print axioms ExplicitRIP.RipSize.BaseFamily.prescribed_columns
