import AccessCostBase

/-! # The budgets for all four choices of prescribed dimension

The comparison is always with the final row count M, including when
the supplied integer is the desired number of columns.
-/

open Filter Real

namespace ExplicitRIP.RipSize.Algorithm.Access

variable {D j E x : ℕ} {c : ℝ}

lemma row_bits (hp : 0 < x) (hf : colBits j E ≤ Nat.log 2 x) : 2^(2*d E) ≤ x := by
  unfold colBits rowBits at hf
  exact Nat.pow_le_of_le_log hp.ne' (by unfold d; omega)

lemma column_bits (j E u : ℕ) : 2^(2*d E) ≤ 2^(rowBits j E + u + 2*j) := by
  apply Nat.pow_le_pow_right (by decide)
  unfold d rowBits
  omega

def MainBounds (a j E M : ℕ) (c : ℝ) : Prop :=
  Bounds a j E M ((M:ℝ)^c) ((M:ℝ)^c)

def SlowBounds (a j E M : ℕ) (c : ℝ) : Prop :=
  Bounds a j E M (log (M:ℝ)^c) (log (M:ℝ)^(c+a))

theorem selected_main (hD : 0 < D) (a : ℕ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      MainBounds a (level x) (exponent D x) x c ∧
      MainBounds a (level x) (exponent D x) (rows D x) c := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (main_bound a hc)
  filter_upwards [eventually_fit hD k] with x hx
  obtain ⟨hj,hf,_,_⟩ := hx
  exact ⟨hk _ hj _ _ _ (row_shape hf).2 (row_bits hf.pos hf.fits),
    hk _ hj _ _ _ (col_shape hf).2.2 (column_bits _ _ _)⟩

theorem selected_slow (hD : 0 < D) (a : ℕ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      SlowBounds a (Slow.level x) (Slow.exponent D x) x c ∧
      SlowBounds a (Slow.level x) (Slow.exponent D x) (Slow.rows D x) c := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (slow_bound a hc)
  filter_upwards [Slow.eventually_fit hD k] with x hx
  obtain ⟨hj,hf,_,_⟩ := hx
  exact ⟨hk _ hj _ _ _ (Slow.row_shape hf).2 (row_bits hf.pos hf.fits),
    hk _ hj _ _ _ (Slow.col_shape hf).2.2 (column_bits _ _ _)⟩

/-- The subpower estimate has no multiplicative constant and holds for
every positive real exponent. It therefore includes positive rationals. -/
theorem subpower (hD : 0 < D) (a : ℕ) (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop,
      (charge a (level x) (exponent D x) : ℝ) ≤ (x:ℝ)^c ∧
      (charge a (level x) (exponent D x) : ℝ) ≤ (rows D x:ℝ)^c := by
  filter_upwards [selected_main hD a hc] with x hx
  exact ⟨hx.1.total,hx.2.total⟩

theorem polylog (hD : 0 < D) (a : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      (charge a (Slow.level x) (Slow.exponent D x) : ℝ) ≤ log (x:ℝ)^(a+1) ∧
      (charge a (Slow.level x) (Slow.exponent D x) : ℝ) ≤ log (Slow.rows D x:ℝ)^(a+1) := by
  filter_upwards [selected_slow hD a (show (0:ℝ)<1 by norm_num)] with x hx
  have he : (1:ℝ)+a = ((a+1:ℕ):ℝ) := by push_cast; ring
  simpa only [he,rpow_natCast] using And.intro hx.1.total hx.2.total

end ExplicitRIP.RipSize.Algorithm.Access

#print axioms ExplicitRIP.RipSize.Algorithm.Access.selected_main
#print axioms ExplicitRIP.RipSize.Algorithm.Access.selected_slow
#print axioms ExplicitRIP.RipSize.Algorithm.Access.subpower
#print axioms ExplicitRIP.RipSize.Algorithm.Access.polylog
