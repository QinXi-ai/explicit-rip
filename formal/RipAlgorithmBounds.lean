import RipAlgorithmBatch
import RipAlgorithmSizes

/-! # Arithmetic and size bounds for the executable parameter choices

These inequalities count candidate words, field-element tuples and bit lengths.
The last estimate converts any bound 2^(B J^11) on setup into a subpower of M.
No running-time model for a Lean implementation is assumed.
-/

open Filter

namespace ExplicitRIP.RipSize.Algorithm

variable {j E M n x : ℕ}

private lemma power_width {k i l : ℕ} (hk : k ≤ M) (hi : 0 < i) (hil : i ≤ l) :
    M^i < 2^((Nat.log 2 M + 1)*l) ∧ k^l < 2^((Nat.log 2 M + 1)*l) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  rw [pow_mul]
  refine ⟨?_,Nat.pow_lt_pow_left (hk.trans_lt h) (hi.trans_le hil).ne'⟩
  exact (Nat.pow_lt_pow_left h hi.ne').trans_le
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hil)

theorem comparison_width {k : ℕ} (hk : k ≤ M) :
    M^200003 < 2^((Nat.log 2 M + 1)*300000) ∧
      k^300000 < 2^((Nat.log 2 M + 1)*300000) :=
  power_width hk (by decide) (by decide)

theorem dimension_width (h : Fit x j E) :
    320000*E ≤ Nat.log 2 x ∧ 80*j ≤ Nat.log 2 x := by
  have hf := h.fits
  rw [colBits,rowBits] at hf
  omega

/-- There are Q trial words. Even the Cartesian product of the trials with
all triples of field elements has size at most the binary length of M. -/
theorem scalar_trials (h : Shape j E M n) :
    (Binary.trials (80*j)).length * Fintype.card (Scalar j)^3 ≤ Nat.log 2 M := by
  rw [Binary.trials_size, scalar_card, Q_bits, ← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 80*j + 80*j*3 ≤ 448*j by omega)).trans
    (Nat.le_log_of_pow_le (by decide : 1 < 2) h.lower)

theorem setup_power (h : Shape j E M n) {B k : ℕ} (hB : B*k ≤ j) :
    (2^(B * batch j ^ 11))^k ≤ M := by
  refine le_trans ?_ h.lower
  rw [← pow_mul, mul_right_comm, batch, ← pow_mul, minimum]
  apply Nat.pow_le_pow_right (by decide)
  have hj : j ≤ 2^(8*j) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.mul_le_mul_right _ (hB.trans hj)).trans_eq ?_
  rw [← pow_add]; congr 1; omega

/-- For every fixed k the k-th power of the stated setup allowance eventually
fits inside the final number of rows, under either prescribed dimension. -/
theorem setup_subpower (B k : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      (2^(B * batch (level x) ^ 11))^k ≤ x ∧
      (2^(B * batch (level x) ^ 11))^k ≤ rows multiplier x := by
  filter_upwards [eventually_fit (D:=multiplier) (Slope.samplerM₂_pos _) (B*k)] with x hx
  exact ⟨setup_power (row_shape hx.2.1).2 hx.1, setup_power (col_shape hx.2.1).2.2 hx.1⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.comparison_width
#print axioms ExplicitRIP.RipSize.Algorithm.dimension_width
#print axioms ExplicitRIP.RipSize.Algorithm.scalar_trials
#print axioms ExplicitRIP.RipSize.Algorithm.setup_power
#print axioms ExplicitRIP.RipSize.Algorithm.setup_subpower
