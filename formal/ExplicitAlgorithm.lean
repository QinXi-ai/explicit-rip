import EntryAlgorithmFamily
import EntryPrecision
import AccessCostLimits

/-!
# Deterministic flat restricted isometries for sparse complex vectors

The integer input is the only parameter of each sign table. In particular
the positive constant C and the threshold implicit in eventually are
not used in the program. The conclusion also holds for the second
dimension rule, with an iterated logarithm in the quantitative estimates.

The statements below concern the output and its approximation error.
The bit implementation of the searches is analyzed separately.
-/

open Filter Topology

namespace ExplicitRIP.RipSize.Algorithm

def Slow.fromRows (M : ℕ) : Signs M (Slow.columns multiplier M) :=
  Slow.byRows multiplier M (base (Slow.level M) (Slow.exponent multiplier M))

def Slow.fromColumns (n : ℕ) : Signs (Slow.rows multiplier n) n :=
  Slow.byColumns multiplier n (base (Slow.level n) (Slow.exponent multiplier n))

/-- Quantitative estimates for the two pairs of deterministic sign programs. -/
theorem explicit_families :
    ∃ C : ℝ, 0 < C ∧
      (Limits atTop C id (columns multiplier) ∧ Limits atTop C (rows multiplier) id ∧
      (∀ᶠ M : ℕ in atTop, Certified C M (columns multiplier M) (normalize (fromRows M))) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧
        Certified C (rows multiplier n) n (normalize (fromColumns n)))) ∧
      (Slow.Limits atTop C id (Slow.columns multiplier) ∧
      Slow.Limits atTop C (Slow.rows multiplier) id ∧
      (∀ᶠ M : ℕ in atTop, Slow.Certified C M (Slow.columns multiplier M)
        (normalize (Slow.fromRows M))) ∧
      (∀ᶠ n : ℕ in atTop, IsSquare (Slow.rows multiplier n) ∧
        Slow.Certified C (Slow.rows multiplier n) n (normalize (Slow.fromColumns n)))) := by
  obtain ⟨C,hC,hb⟩ := generated_tables
  exact ⟨C,hC,generated_limits hC hb,Slow.signed_limits base (Slope.samplerM₂_pos _) hC.le hb⟩

/-- Readable form of the full-support conclusion with prescribed rows.
The same sign program works for every complex input and every precision.
The sharper rate and the prescribed-column version are in explicit_families. -/
theorem full_support :
    Tendsto (fun M : ℕ ↦ (M : ℝ) / columns multiplier M) atTop (𝓝 0) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ M : ℕ in atTop,
        δ M ≤ 1/2 ∧
        (∀ i, (∑ r, ‖normalize (fromRows M) r i‖^2) = 1) ∧
        (∀ p : ℕ, ∀ r i, ‖(approximate (fromRows M) p r i : ℂ) / 2^p -
          normalize (fromRows M) r i‖ < ((2:ℝ)^p)⁻¹) ∧
        SparseEnergy (normalize (fromRows M))
          ⌈(M:ℝ)^(2/3 + 1/100000 : ℝ)⌉₊ (δ M) := by
  obtain ⟨C,_,⟨hr,_,h,_⟩,_⟩ := explicit_families
  refine ⟨hr.ratio,distortion C,hr.decay,?_⟩
  filter_upwards [h] with M hM
  exact ⟨hM.small,hM.columns,approximate_error (fromRows M),hM.energy⟩

/-- Direct form with a prescribed number of columns. -/
theorem full_support_columns :
    Tendsto (fun n : ℕ ↦ (rows multiplier n : ℝ) / n) atTop (𝓝 0) ∧
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        IsSquare (rows multiplier n) ∧ δ n ≤ 1/2 ∧
        (∀ i, (∑ r, ‖normalize (fromColumns n) r i‖^2) = 1) ∧
        (∀ p : ℕ, ∀ r i, ‖(approximate (fromColumns n) p r i : ℂ) / 2^p -
          normalize (fromColumns n) r i‖ < ((2:ℝ)^p)⁻¹) ∧
        SparseEnergy (normalize (fromColumns n))
          ⌈(rows multiplier n:ℝ)^(2/3 + 1/100000 : ℝ)⌉₊ (δ n) := by
  obtain ⟨C,_,⟨_,hk,_,h⟩,_⟩ := explicit_families
  refine ⟨hk.ratio,fun n ↦ distortion C (rows multiplier n),hk.decay,?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn.1,hn.2.small,hn.2.columns,approximate_error (fromColumns n),hn.2.energy⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Slow.fromRows
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.fromColumns
#print axioms ExplicitRIP.RipSize.Algorithm.explicit_families
#print axioms ExplicitRIP.RipSize.Algorithm.full_support
#print axioms ExplicitRIP.RipSize.Algorithm.full_support_columns
