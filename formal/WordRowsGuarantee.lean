import WordRowsSchedule
import RipSolution

/-! # Quantitative RIP for the table with prescribed rows

We reapply the partial-stack estimate to the deterministic base signs.
The distortion is computed over all supports up to the full base order.
The exact signs, precision bound and sparse-vector inequalities concern
this same row table.
-/

open Filter ExplicitRIP.Statement ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.Schedule

namespace ExplicitRIP.Bounded.Construction

theorem row_exact_entry (m : ℕ) (i : Fin m) (j : Fin (N m)) :
    Statement.matrix (rowTable m) i j =
      if rowTable m i j then ((Real.sqrt (m : ℝ) : ℂ))⁻¹ else -((Real.sqrt (m : ℝ) : ℂ))⁻¹ :=
  rfl

set_option exponentiation.threshold 960100 in
theorem rowGuarantee : ∃ C : ℝ, 0 < C ∧
    Guarantee (Real.log ∘ Real.log) C id (Slow.columns multiplier) Slow.order rowTable := by
  obtain ⟨c, hc, hb⟩ := uniform
  have hd : 0 < multiplier := Slope.samplerM₂_pos _
  obtain ⟨hs, _, hfinal, _⟩ := Slow.signed_limits signs hd hc.le hb
  have hflat : ∀ᶠ m : ℕ in atTop,
      FlatRIP (Algorithm.normalize (rowTable m)) (Slow.order m) (Slow.distortion c m) := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp hb
    filter_upwards [Slow.eventually_fit hd a] with m hm
    obtain ⟨hj, hf, hE, hdiv⟩ := hm
    exact (Slow.resizeRows_rip hf hc.le (ha _ hj _ hE hdiv)).mono le_rfl
      ((Slow.row_shape hf).2.decay (B := 2*c+1) (by positivity))
  have hlim := gram_limit (A := rowTable) (k := Slow.order) hs.decay hflat
  have ht := problem_nine.2.2.2.1
  have hC : 0 < 8*(2*c+1) := by positivity
  refine ⟨_, hC, hs.rows, hs.columns, hs.ratio, hlim, ht.exponent, ht.below, ht.above,
    fun m ↦ approximate_error (rowTable m), ?_⟩
  filter_upwards [hfinal, hflat,
    (Slow.loglog_rows hs.rows).eventually (eventually_ge_atTop 0)] with m hf h hl
  change 0 ≤ Real.log (Real.log (m : ℝ)) at hl
  have he := h.gramDelta_le (by unfold Slow.distortion; positivity)
  exact ⟨hf.proven.1.lower, hf.proven.1.upper, he, he.trans hf.small, hf.columns,
    sparse_energy_of_gramDelta_le le_rfl⟩

end ExplicitRIP.Bounded.Construction

#print axioms ExplicitRIP.Bounded.Construction.row_exact_entry
#print axioms ExplicitRIP.Bounded.Construction.rowGuarantee
