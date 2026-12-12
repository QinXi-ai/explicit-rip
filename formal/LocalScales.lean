import HotOperator

/-!
# Parameters for signed Walsh modulation

All powers are taken at the same real parameter `T`. The two fixed moment
constants can be different. Their product costs at most a power 1.726 in
the dual-coset argument, and the right one costs 0.11 on each line.
-/

open Filter Real

namespace ExplicitRIP.Walsh
noncomputable section

/-- The two-sided layer loss fits into the remaining exponent. -/
private lemma eventually_layer_loss (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, 2 * (1 + log (T ^ D)) ≤ T ^ ((2 : ℝ) / 1000) := by
  have hr : 0 < (2 : ℝ) / 1000 := by norm_num
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_atTop.mp (tendsto_rpow_atTop hr) 4,
    ((isLittleO_log_rpow_atTop hr).const_mul_left D).def
      (show 0 < (1 : ℝ) / 4 by norm_num)] with T hT hlarge hlog
  rw [log_rpow hT]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (rpow_nonneg hT.le _)] at hlog
  linarith only [hlarge, (le_abs_self _).trans hlog]

/-- After the layer loss, each of the hot and cold terms is bounded by
`T ^ (-20/1000)`. Squaring the remaining loss gives the desired bound. -/
private lemma local_layer_bound {T : ℝ} (hT : 1 ≤ T) :
    let q := T^3200
    let S := q * T ^ ((80 : ℝ) / 100)
    let δ := T ^ (-(22 : ℝ) / 1000)
    let t := T ^ (-(81 : ℝ) / 100)
    1 ≤ S → 2 * (1 + log S) ≤ T ^ ((2 : ℝ) / 1000) →
      (1 + log S)^2 * (2 * ((1 + log S) * δ + S^2 * t^2 / q^2)) ≤
        (T ^ (-(8 : ℝ) / 1000))^2 := by
  intro q S δ t hS hloss
  have hp := zero_lt_one.trans_le hT
  have hl : 0 ≤ 1 + log S := add_nonneg zero_le_one (log_nonneg hS)
  have hhot : (1 + log S) * δ ≤ T ^ (-(20 : ℝ) / 1000) := by
    calc
      _ ≤ T ^ ((2 : ℝ) / 1000) * δ :=
        mul_le_mul_of_nonneg_right (by linarith only [hl, hloss]) (rpow_nonneg hp.le _)
      _ = _ := by
        unfold δ
        rw [← rpow_add hp]
        exact congrArg (fun r : ℝ ↦ T ^ r) (by norm_num)
  have hcold : S^2 * t^2 / q^2 = T ^ (-(20 : ℝ) / 1000) := by
    simp only [S, q, t, ← rpow_natCast T, ← rpow_add hp,
      ← rpow_mul_natCast hp.le, ← rpow_sub hp]
    exact congrArg (fun r : ℝ ↦ T ^ r) (by norm_num)
  rw [hcold]
  calc
    _ ≤ (1 + log S)^2 * (2 * (T ^ (-(20 : ℝ) / 1000) + T ^ (-(20 : ℝ) / 1000))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add_left hhot _) (by norm_num)) (sq_nonneg _)
    _ = (2 * (1 + log S))^2 * T ^ (-(20 : ℝ) / 1000) := by ring
    _ ≤ (T ^ ((2 : ℝ) / 1000))^2 * T ^ (-(20 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hloss _)
        (rpow_nonneg hp.le _)
    _ = _ := by
      simp only [← rpow_mul_natCast hp.le, ← rpow_add hp]
      exact congrArg (fun r : ℝ ↦ T ^ r) (by norm_num)

private lemma moment_scale {T : ℝ} (hp : 0 < T) (C : ℝ) (n : ℕ) :
    C * T / T^n = C * T ^ ((1 : ℝ) - n) := by
  rw [rpow_sub hp, rpow_one, rpow_natCast, mul_div_assoc]

/-- The choices for moments of orders 222 and 224, simultaneously with
the squared operator bound and the line estimate from the 224th moment. -/
theorem eventually_local_scales {C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    ∀ᶠ T : ℝ in atTop,
      let q := T^3200
      let S := q * T ^ ((80 : ℝ) / 100)
      let M := q / T^39
      let δ := T ^ (-(22 : ℝ) / 1000)
      let K := T ^ ((1644 : ℝ) / 1000)
      let t := T ^ (-(81 : ℝ) / 100)
      let L := C₁ * T / T^111
      let R := C₂ * T / T^112
      Scales 221 (q^2) S M δ K t L R ∧
        (1 + log S)^2 * (2 * ((1 + log S) * δ + S^2 * t^2 / q^2)) ≤
          (T ^ (-(8 : ℝ) / 1000))^2 ∧
        R * (T ^ ((99 : ℝ) / 100))^111 ≤ 1 / T ∧ M ≤ q := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_layer_loss ((3200 : ℕ) + (80 : ℝ) / 100),
    (tendsto_rpow_atTop (show 0 < (1726 : ℝ) / 1000 by norm_num)).eventually
      (eventually_gt_atTop (C₁ * C₂)),
    tendsto_atTop.mp (tendsto_rpow_atTop (show 0 < (11 : ℝ) / 100 by norm_num)) C₂]
      with T hT hloss hgap hline
  intro q S M δ K t L R
  have hp := zero_lt_one.trans_le hT
  rw [rpow_add hp, rpow_natCast] at hloss
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT)
    (one_le_rpow hT (by norm_num))
  refine ⟨?_, local_layer_bound hT hS hloss, ?_, div_le_self (pow_nonneg hp.le _)
    (one_le_pow₀ hT)⟩
  · refine ⟨hS, div_nonneg (pow_nonneg hp.le _) (pow_nonneg hp.le _),
      rpow_pos_of_pos hp _, rpow_le_one_of_one_le_of_nonpos hT (by norm_num),
      rpow_pos_of_pos hp _, rpow_nonneg hp.le _,
      div_nonneg (mul_nonneg h₁ hp.le) (pow_nonneg hp.le _),
      div_nonneg (mul_nonneg h₂ hp.le) (pow_nonneg hp.le _), ?_, ?_, ?_⟩
    · simp only [S, q, δ, K, ← rpow_natCast T, ← rpow_mul_natCast hp.le, ← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le hT (by norm_num)
    · simp only [M, S, q, K, δ, ← rpow_natCast T, ← rpow_sub hp,
        ← rpow_mul_natCast hp.le, ← rpow_add hp]
      exact rpow_le_rpow_of_exponent_le hT (by norm_num)
    · unfold L R K δ t
      rw [moment_scale hp, moment_scale hp, mul_mul_mul_comm, mul_assoc]
      simp only [← rpow_mul_natCast hp.le, ← rpow_add hp]
      refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hgap (rpow_pos_of_pos hp _)) ?_
      rw [← rpow_add hp]
      exact congrArg (fun r : ℝ ↦ T ^ r) (by norm_num)
  · unfold R
    rw [moment_scale hp, mul_assoc, one_div, ← rpow_neg_one]
    refine le_trans (mul_le_mul_of_nonneg_right hline (by positivity)) ?_
    simp only [← rpow_mul_natCast hp.le, ← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hT (by norm_num)

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.eventually_local_scales
