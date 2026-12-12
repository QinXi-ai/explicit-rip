import RipLog

/-! # Exact evaluation of the support ceiling by integer comparisons -/

namespace ExplicitRIP.RipSize.Algorithm

/-- Binary search for the first true comparison on a closed integer interval.
The fuel counts comparisons, including any unused steps on singleton intervals. -/
def bisect (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1, l, r =>
    let m := (l+r)/2
    if p m then bisect p n l m else bisect p n (m+1) r

theorem bisect_eq {p : ℕ → Bool} {k : ℕ} (hp : ∀ x, p x = true ↔ k ≤ x)
    {n l r : ℕ} (hl : l ≤ k) (hr : k ≤ r) (hw : r < l + 2^n) :
    bisect p n l r = k := by
  induction n generalizing l r with
  | zero =>
    rw [bisect]
    simp only [pow_zero] at hw
    omega
  | succ n ih =>
    rw [pow_succ] at hw
    rw [bisect]
    dsimp only
    split
    · rename_i h
      exact ih hl ((hp _).mp h) (by omega)
    · rename_i h
      rw [hp] at h
      exact ih (by omega) hr (by omega)

/-- Evaluate the fixed power of M once. At most one comparison is used per
binary digit of M, with no real-valued comparison even at a perfect power. -/
def support (M : ℕ) :=
  let p := M ^ 200003
  bisect (fun k ↦ decide (p ≤ k ^ 300000)) (Nat.log 2 M + 1) 0 M

theorem targetK_le_iff (M k : ℕ) : targetK M ≤ k ↔ M^200003 ≤ k^300000 := by
  rw [targetK, Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (300000:ℕ) ≠ 0), ← Real.rpow_mul_natCast (by positivity),
    show (2/3 + 1/100000 : ℝ) * (↑(300000 : ℕ) : ℝ) = (↑(200003 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact_mod_cast Iff.rfl

private lemma pow_order (x : ℕ) {i j : ℕ} (hi : 0 < i) (hij : i ≤ j) : x^i ≤ x^j := by
  rcases Nat.eq_zero_or_pos x with h|h
  · rw [h, zero_pow hi.ne']; exact Nat.zero_le _
  · exact Nat.pow_le_pow_right h hij

theorem support_eq (M : ℕ) : support M = targetK M := by
  apply bisect_eq
  · intro k
    rw [decide_eq_true_eq,targetK_le_iff]
  · exact Nat.zero_le _
  · rw [targetK_le_iff]
    exact pow_order M (by decide) (by decide)
  · rw [zero_add]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) M

theorem support_spec (M : ℕ) :
    M^200003 ≤ (support M)^300000 ∧ ∀ k < support M, k^300000 < M^200003 := by
  simp only [support_eq, ← targetK_le_iff, le_refl, true_and]
  intro k hk
  exact lt_of_not_ge (fun h ↦ hk.not_ge ((targetK_le_iff _ _).mpr h))

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.bisect_eq
#print axioms ExplicitRIP.RipSize.Algorithm.targetK_le_iff
#print axioms ExplicitRIP.RipSize.Algorithm.support_eq
#print axioms ExplicitRIP.RipSize.Algorithm.support_spec
