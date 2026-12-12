import SlopeStages

/-! # Exact stopping time of the entropy-rate recurrence -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


set_option exponentiation.threshold 5000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

private lemma last_low :
    slopeInitial * ((201 : ℝ) / 200)^2492 ≤ 10/17 := by
  norm_num [slopeInitial, slopeGamma]

private lemma first_high :
    10/17 ≤ slopeInitial * ((201 : ℝ) / 200)^2493 := by
  norm_num [slopeInitial, slopeGamma]

private lemma first_pass :
    (1 - slopeInitial * ((201 : ℝ) / 200)^2493)*((139:ℝ)/140)^1966 ≤ targetLoss := by
  norm_num [slopeInitial, slopeGamma, targetLoss]

private lemma last_miss :
    targetLoss + (1:ℝ)/1000000000000000 ≤ (1 - slopeInitial * ((201 : ℝ) / 200)^2493)*((139:ℝ)/140)^1965 := by
  norm_num [slopeInitial, slopeGamma, targetLoss]

theorem rate_strict : StrictMono rate := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [rate]
  exact lt_add_of_pos_right _ (gain_spec j).1

theorem rate_first_phase (b : ℕ) (hb : b ≤ 2493) :
    rate b = slopeInitial * ((201 : ℝ)/200)^b := by
  induction b with
  | zero => rw [rate, pow_zero, mul_one]
  | succ b ih =>
    have hl := ih (by omega)
    have hh : rate b ≤ 10/17 := by
      rw [hl]
      have hh' : ((201:ℝ)/200)^b ≤ ((201:ℝ)/200)^(2492:ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hm := mul_le_mul_of_nonneg_left hh' slopeInitial_pos.le
      apply hm.trans
      exact last_low
    have hle : rate b / 200 ≤ (1 - rate b) / 140 := by linarith only [hh]
    rw [rate, slopeGain, min_eq_left hle, hl, pow_succ]
    ring

theorem rate_second_phase (b : ℕ) :
    1 - rate (2493+b) =
      (1 - slopeInitial * ((201 : ℝ)/200)^2493) * ((139:ℝ)/140)^b := by
  induction b with
  | zero => rw [Nat.add_zero, pow_zero, mul_one, rate_first_phase 2493 le_rfl]
  | succ b ih =>
    have hh : 10/17 ≤ rate (2493+b) := by
      apply le_trans _ (rate_strict.monotone (Nat.le_add_right 2493 b))
      rw [rate_first_phase 2493 le_rfl]
      exact first_high
    have hle : (1-rate (2493+b)) / 140 ≤ rate (2493+b)/200 := by linarith only [hh]
    have hr (n : ℕ) : rate (n+1) = rate n + slopeGain (rate n) := by rw [rate]
    rw [← Nat.add_assoc, hr, slopeGain, min_eq_right hle, pow_succ _ b,
      ← mul_assoc, ← ih]
    ring

theorem rate_4459 : 1 - targetLoss ≤ rate 4459 := by
  have h := (rate_second_phase 1966).trans_le first_pass
  exact sub_le_comm.mp h

theorem rate_minimal (n : ℕ) (hn : n < 4459) : rate n < 1 - targetLoss := by
  have hm : targetLoss + (1:ℝ)/1000000000000000 ≤ 1 - rate (2493+1965) := by
    rw [rate_second_phase]
    exact last_miss
  have close (x y : ℝ) (h : targetLoss + (1:ℝ)/1000000000000000 ≤ 1-x)
      (hl : y ≤ x) : y < 1 - targetLoss := by linarith only [h, hl]
  exact close _ _ hm (rate_strict.monotone (show n ≤ 2493+1965 by omega))

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.rate_4459
#print axioms ExplicitRIP.Slope.rate_minimal
