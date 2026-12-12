import CubicBase

/-!
# Counting low-rank directions and choosing one axis rank

Both deductions use the same strict lower bound on the unnormalized
second moment. On the axis, taking the floor of the binary logarithm
of a bucket size loses at most a factor of two.
-/

open Real Finset

namespace ExplicitRIP.Cubic
noncomputable section

variable {ι : Type} {r n h : ℕ} {η : ℝ}

private lemma bias_square_mass {A : Finset ι}
    (hfail : 4 * Real.sqrt ((r : ℝ) + 1) *
      (2 : ℝ) ^ ((4 * (n : ℝ) - 3 * (r : ℝ)) / 8) < η)
    (hc : A.card = 2 ^ h) :
    16 * ((r : ℝ) + 1) * (2 : ℝ) ^ ((4 * (n : ℝ) - 3 * (r : ℝ)) / 4 + h) <
      η ^ 2 * A.card := by
  have hlt := pow_lt_pow_left₀ hfail (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  have hp : 0 < (A.card : ℝ) := by rw [hc]; positivity
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right hlt hp)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← rpow_mul_natCast (show (0 : ℝ) ≤ 2 by norm_num),
    rpow_add (show (0 : ℝ) < 2 by norm_num), rpow_natCast, hc, Nat.cast_pow]
  push_cast
  rw [show (4 * (n : ℝ) - 3 * (r : ℝ)) / 8 * 2 =
    (4 * (n : ℝ) - 3 * (r : ℝ)) / 4 by ring]
  ring

/-- If the bias bound fails, the directions of rank at most n/3
cannot fit in a set of dimension less than r - n/8. -/
theorem low_count (W : Finset ι) (R : ι → ℕ)
    (hr : 147 * n ≤ 100 * r) (hr' : 2 * r ≤ 3 * n) (hn : 100 ≤ n)
    (hfail : 4 * Real.sqrt ((r : ℝ) + 1) *
      (2 : ℝ) ^ ((4 * (n : ℝ) - 3 * (r : ℝ)) / 8) < η)
    (hc : W.card = 2 ^ r)
    (ha : η ^ 2 * W.card ≤ ∑ v ∈ W, (2 : ℝ) ^ (-((R v : ℝ) / 2)))
    (cg : ℕ) (hcg : (W.filter (fun v ↦ 3 * R v ≤ n)).card ≤ 2 ^ cg) :
    8 * r ≤ 8 * cg + n := by
  let b := (4 * (n : ℝ) - 3 * (r : ℝ)) / 4
  have hb : -(n : ℝ) / 8 ≤ b := by
    have hreal : 2 * (r : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hr'
    unfold b
    linarith
  have hmass : 16 * ((r : ℝ) + 1) * (2 : ℝ) ^ (b + r) <
      ∑ v ∈ W, (2 : ℝ) ^ (-((R v : ℝ) / 2)) :=
    (bias_square_mass hfail hc).trans_le ha
  have hsum : (∑ v ∈ W, (2 : ℝ) ^ (-((R v : ℝ) / 2))) ≤
      ∑ v ∈ W, ((if 3 * R v ≤ n then 1 else 0) + (2 : ℝ) ^ b) := by
    refine sum_le_sum fun v _ ↦ ?_
    split
    · exact (rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        exact neg_nonpos.mpr (by positivity))).trans (le_add_of_nonneg_right (by positivity))
    · rename_i hv
      have hv' : (n : ℝ) < 3 * (R v : ℝ) := by exact_mod_cast lt_of_not_ge hv
      rw [zero_add]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, hc, Nat.cast_pow,
    Nat.cast_ofNat, mul_comm ((2 : ℝ)^r), ← rpow_natCast 2 r,
    ← rpow_add (by norm_num : (0 : ℝ) < 2)] at hsum
  by_contra! hsmall
  have hsmall' : 8 * (cg : ℝ) + n < 8 * (r : ℝ) := by exact_mod_cast hsmall
  have hlow : ((W.filter (fun v ↦ 3 * R v ≤ n)).card : ℝ) ≤ (2 : ℝ) ^ (b + r) := by
    apply le_trans (b := (2 : ℝ) ^ cg) (by exact_mod_cast hcg)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscale : 2 * (2 : ℝ) ^ (b + r) ≤ 16 * ((r : ℝ) + 1) * (2 : ℝ) ^ (b + r) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [hmass, hsum, hlow, hscale]

/-- If a nonempty bucket does not meet the desired exponent inequality,
use its binary logarithm to bound its total contribution. -/
private lemma bucket_mass {k M : ℕ} (hM : M ≤ 2 ^ h)
    (hbad : ∀ d : ℕ, 2 ^ d ≤ M → d ≤ h → 3 * r + 4 * d ≤ 4 * (k + h) + 4 * n + 8) :
    (M : ℝ) * (2 : ℝ) ^ (-(k : ℝ)) ≤
      8 * (2 : ℝ) ^ ((4 * (n : ℝ) - 3 * (r : ℝ)) / 4 + h) := by
  by_cases hz : M = 0
  · rw [hz, Nat.cast_zero, zero_mul]
    positivity
  let d := Nat.log 2 M
  have hd : 2 ^ d ≤ M := Nat.pow_log_le_self 2 hz
  have hdh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hd.trans hM)
  have hl : 3 * (r : ℝ) + 4 * (d : ℝ) ≤ 4 * ((k : ℝ) + h) + 4 * (n : ℝ) + 8 := by
    exact_mod_cast hbad d hd hdh
  have hm : (M : ℝ) ≤ (2 : ℝ) ^ (d+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (2 : ℝ) ^ (-(k : ℝ)))).trans
  rw [← rpow_natCast 2 (d+1), ← rpow_add (by norm_num : (0 : ℝ) < 2),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

/-- Group by rank after removing the zero vector. The estimate also holds
when the given finite set omits zero. -/
private lemma split_axis_sum [Zero ι] [DecidableEq ι] (A : Finset ι) (R : ι → ℕ)
    (hb : ∀ v ∈ A, R v ≤ r) :
    (∑ v ∈ A, (2 : ℝ) ^ (-(R v : ℝ))) ≤
      (∑ k ∈ range (r+1), ((A.filter (fun v ↦ v ≠ 0 ∧ R v = k)).card : ℝ) *
        (2 : ℝ) ^ (-(k : ℝ))) + 1 := by
  let f (v : ι) := (2 : ℝ) ^ (-(R v : ℝ))
  have hzero : ∑ v ∈ A, f v ≤ (∑ v ∈ A.filter (· ≠ 0), f v) + 1 := by
    rw [filter_ne']
    by_cases h0 : 0 ∈ A
    · rw [← sum_erase_add A f h0]
      exact add_le_add_right
        (rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))) _
    rw [erase_eq_of_notMem h0]
    exact le_add_of_nonneg_right zero_le_one
  have hmaps : ∀ v ∈ A.filter (· ≠ 0), R v ∈ range (r+1) :=
    fun v hv ↦ mem_range.mpr (Nat.lt_succ_of_le (hb v (mem_filter.mp hv).1))
  apply hzero.trans_eq
  rw [← sum_fiberwise_of_maps_to hmaps f]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [filter_filter, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv ↦ ?_
  unfold f
  rw [(mem_filter.mp hv).2.2]

/-- Some nonzero rank bucket has binary size at least d and enough
weighted mass to force the strict arithmetic inequality. -/
theorem axis_bucket [Zero ι] [DecidableEq ι] (A : Finset ι) (R : ι → ℕ)
    (hr : 147 * n ≤ 100 * r) (hr' : 2 * r ≤ 3 * n) (hn : 100 ≤ n)
    (hfail : 4 * Real.sqrt ((r : ℝ) + 1) *
      (2 : ℝ) ^ ((4 * (n : ℝ) - 3 * (r : ℝ)) / 8) < η)
    (hc : A.card = 2 ^ h) (hbig : 30 * n ≤ 100 * h) (hb : ∀ v ∈ A, R v ≤ r)
    (ha : η ^ 2 * A.card ≤ ∑ v ∈ A, (2 : ℝ) ^ (-(R v : ℝ))) :
    ∃ k d : ℕ, 2 ^ d ≤ (A.filter (fun v ↦ v ≠ 0 ∧ R v = k)).card ∧ d ≤ h ∧
      4 * (k+h) + 4 * n + 8 < 3 * r + 4 * d := by
  let B := (2 : ℝ) ^ ((4 * (n : ℝ) - 3 * (r : ℝ)) / 4 + h)
  have hmass : 16 * ((r : ℝ) + 1) * B <
      (∑ k ∈ range (r+1), ((A.filter (fun v ↦ v ≠ 0 ∧ R v = k)).card : ℝ) *
        (2 : ℝ) ^ (-(k : ℝ))) + 1 :=
    (bias_square_mass hfail hc).trans_le (ha.trans (split_axis_sum A R hb))
  by_contra! hbad
  have hsum : (∑ k ∈ range (r+1), ((A.filter (fun v ↦ v ≠ 0 ∧ R v = k)).card : ℝ) *
      (2 : ℝ) ^ (-(k : ℝ))) ≤ ∑ _k ∈ range (r+1), 8 * B := by
    refine sum_le_sum fun k _ ↦ bucket_mass ((card_filter_le A _).trans_eq hc) ?_
    exact hbad k
  rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one] at hsum
  have hB : 1 ≤ B := by
    apply one_le_rpow (by norm_num)
    have hu : 2 * (r : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hr'
    have hl : 30 * (n : ℝ) ≤ 100 * (h : ℝ) := by exact_mod_cast hbig
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod : 1 ≤ ((r : ℝ) + 1) * B := one_le_mul_of_one_le_of_one_le (by linarith) hB
  linarith only [hprod, hsum, hmass]

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.low_count
#print axioms ExplicitRIP.Cubic.axis_bucket
