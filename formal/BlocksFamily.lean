import BlocksResize
import ExplicitAlgorithm

/-! # Independent choices in every class of every copy at final dimensions -/

open Filter Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.RipSize.Blocks
noncomputable section

variable {C : ℝ}

/-- A pair of conclusions indexed by a single input x. In the first
conclusion x is the number of rows, in the second it is the number
of columns. All vectors are unrestricted on the frame index. -/
def Both (C : ℝ) (j E x : ℕ) (δ : ℝ → ℕ → ℝ) : Prop :=
  ∃ a : Admissible j E,
    (∀ v, RowInputs a x v →
      Bound (normalize (resizeRows j E x (base j E))) (δ C x) v) ∧
    (∀ v, ColumnInputs a x v →
      Bound (normalize (resizeColumns j E x (base j E)))
        (δ C (2^(rowBits j E + colTensor j E x + 2*j))) v)

theorem prescribed (hC : 0 < C) (hb : ClassFamily C) :
    ∀ᶠ x : ℕ in atTop, Both C (level x) (exponent multiplier x) x distortion := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_fit (D := multiplier) (Slope.samplerM₂_pos _) k] with x hx
  obtain ⟨hj,hf,hE,hd⟩ := hx
  obtain ⟨a,ha⟩ := hk _ hj _ hE hd
  refine ⟨a,fun v hv ↦ ?_,fun v hv ↦ ?_⟩
  · exact (ha.resize_rows hC.le (row_copies hf).1 v hv).mono
      ((row_shape hf).2.decay (by positivity))
  · exact (ha.resize_columns hC.le (col_shape hf).1 v hv).mono
      ((col_shape hf).2.2.decay (by positivity))

theorem prescribed_slow (hC : 0 < C) (hb : ClassFamily C) :
    ∀ᶠ x : ℕ in atTop, Both C (Slow.level x) (Slow.exponent multiplier x) x Slow.distortion := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hb
  filter_upwards [Slow.eventually_fit (D := multiplier) (Slope.samplerM₂_pos _) k] with x hx
  obtain ⟨hj,hf,hE,hd⟩ := hx
  obtain ⟨a,ha⟩ := hk _ hj _ hE hd
  refine ⟨a,fun v hv ↦ ?_,fun v hv ↦ ?_⟩
  · exact (ha.resize_rows hC.le (Slow.row_copies hf).1 v hv).mono
      ((Slow.row_shape hf).2.decay (by positivity))
  · exact (ha.resize_columns hC.le (Slow.col_shape hf).1 v hv).mono
      ((Slow.col_shape hf).2.2.decay (by positivity))

theorem all_classes :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ x : ℕ in atTop, Both C (level x) (exponent multiplier x) x distortion) ∧
      (∀ᶠ x : ℕ in atTop, Both C (Slow.level x) (Slow.exponent multiplier x) x Slow.distortion) := by
  obtain ⟨C,hC,hb⟩ := generated_classes
  exact ⟨C,hC,prescribed hC hb,prescribed_slow hC hb⟩

end
end ExplicitRIP.RipSize.Blocks

#print axioms ExplicitRIP.RipSize.Blocks.prescribed
#print axioms ExplicitRIP.RipSize.Blocks.prescribed_slow
#print axioms ExplicitRIP.RipSize.Blocks.all_classes
