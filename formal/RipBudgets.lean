import RipBudgetsErrors
import RipBudgetsLists
import RipBudgetsOccupancy
import RipBudgetsSources
import LineLists

/-! # Applying the numerical estimates to finite labels and additive subgroups

The eventual choice theorem is `eventual_sources`. Its `admissible` field
supplies the hypotheses of all estimates in this module and its imports.
-/

open ExplicitRIP.Slope ExplicitRIP.LineLists

namespace ExplicitRIP.RipSize

variable {j E : ℕ}

lemma b_pos (j : ℕ) : 0 < b j := Nat.mul_pos (by decide) (batch_pos j)
lemma T_pos (E : ℕ) : 0 < (T E : ℝ) := by rw [T_bin]; exact bin_pos _
lemma q_pos (E : ℕ) : 0 < (q E : ℝ) := by rw [q_bin]; exact bin_pos _
lemma pop_pos (E : ℕ) : 0 < pop E := by unfold pop; positivity
lemma slot_pos (E : ℕ) : 0 < slot E := by rw [slot_bin]; exact bin_pos _
lemma δ_pos (E : ℕ) : 0 < δ E := by rw [δ_bin]; exact bin_pos _
lemma cutoff_pos (E : ℕ) : 0 < cutoff E := by rw [cutoff_bin]; exact bin_pos _

lemma Admissible.directions (a : Admissible j E) : 2*b j < Q j := by
  have hb : 6400000 < batch j := lt_of_lt_of_le (by decide : 6400000 < 2^23)
    (Nat.pow_le_pow_right (by decide) (by have := a.pos; omega))
  rw [b, samplerB, Q, sq, ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hb (batch_pos j)

lemma Admissible.blocks_dvd (a : Admissible j E) : b j ∣ m j E :=
  (dvd_mul_right _ _).trans a.m_dvd

lemma Admissible.restriction_card (a : Admissible j E) :
    Q j ^ (m j E / b j) = U j E := by
  rw [Q_bits, ← pow_mul, U]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (b_pos j)
  rw [mul_left_comm, Nat.mul_div_cancel' a.blocks_dvd, a.field_degree, a.d_eq]

lemma Admissible.H₁_card (a : Admissible j E) :
    H₁ j E ^ (b j * samplerM₁ 4459) = q E := by
  rw [H₁, ← pow_mul, mul_left_comm, Nat.div_mul_cancel a.sampler₁_dvd, a.d_eq, q]

lemma Admissible.H₂_card (a : Admissible j E) :
    H₂ j E ^ (b j * samplerM₂ 4459) = q E := by
  rw [H₂, ← pow_mul, mul_left_comm, Nat.div_mul_cancel a.sampler_dvd, a.d_eq, q]

lemma R₀_lt_bound {n : ℕ} (hn : n < R₀ j E) :
    (n : ℝ) ≤ atom slopeGamma (n₀ j E) * U j E := by
  have hn' : (n : ℝ) + 1 ≤ R₀ j E := by exact_mod_cast hn
  exact (le_sub_iff_add_le.mpr hn').trans (R₀_upper j E)

theorem heavy_card {X Y V : Type} [DecidableEq V] (S : Finset X) (D : Finset Y)
    (f : X → V) (g : Y → V) (hs : S.card ≤ baseK E) (hd : D.card ≤ baseK E)
    {τ : ℝ} (hτ : τ = cutoff E) : (heavyLabels S D f g τ).card ≤ heavyMax E := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have hs' : (S.card : ℝ) ≤ baseK E := Nat.cast_le.mpr hs
  have hd' : (D.card : ℝ) ≤ baseK E := Nat.cast_le.mpr hd
  have ht : 0 < τ := by rw [hτ, cutoff_bin]; exact bin_pos _
  refine (heavy_count S D f g ht hs' hd').trans ?_
  rw [hτ]
  exact heavy_budget E

/-- A possibly smaller tag set or subgroup also fits both list budgets. -/
theorem ListBudget.fits {H : ℕ} (z : ListBudget j E H)
    {I C V : Type} [Fintype I] [Fintype C] [AddCommGroup V]
    {B : AddSubgroup V} [Fintype B] (hc : Fintype.card C ≤ H)
    (hi : Fintype.card I ≤ A j E) (hb : Fintype.card B ≤ W j E) :
    Fits C I B (heavyMax E) (pop E) (projectionBudget (T E : ℝ)) := by
  refine projection_fits (T_pos E).le (pop_pos E) ?_ ?_
  · refine le_trans ?_ z.total
    push_cast
    gcongr
  · refine le_trans ?_ z.overlap
    rw [sq, ← mul_assoc]
    push_cast
    gcongr

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Admissible.restriction_card
#print axioms ExplicitRIP.RipSize.heavy_card
#print axioms ExplicitRIP.RipSize.ListBudget.fits
#print axioms ExplicitRIP.RipSize.eventual_sources
