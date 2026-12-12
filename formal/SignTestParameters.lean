import SignTestFamily

/-! # Frame dimensions J², J⁷, J⁴ and J^(111/10) -/

open Real Filter

namespace ExplicitRIP.SignTest
noncomputable section

lemma scale_rows {J n : ℕ} (hj : 2^160 ≤ J) (hn : n^10 = J^111) :
    65536 * (J^7 * J^4) ≤ n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
  rw [hn, ← pow_add, mul_pow, ← pow_mul]
  calc
    _ ≤ J * J^((7+4)*10) := Nat.mul_le_mul_right _ (by exact hj)
    _ = J^111 := (pow_succ' J 110).symm

lemma scale_groups {J : ℕ} (hj : 0 < J) : ((J^2 : ℕ) : ℝ) ≤ exp ((J^4 : ℕ) : ℝ) := by
  have h : ((J^2 : ℕ) : ℝ) ≤ ((J^4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hj (by decide : 2 ≤ 4)
  exact (h.trans (le_add_of_nonneg_right zero_le_one)).trans (add_one_le_exp _)

/-- Arbitrary finite index types of the prescribed sizes. -/
theorem family_at_scale (G N I R : Type) [Fintype G] [Fintype N] [DecidableEq N]
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    {J : ℕ} (hj : 2^160 ≤ J) (hg : Fintype.card G = J^2)
    (hn : (Fintype.card N)^10 = J^111)
    (hi : Fintype.card I = J^7) (hr : Fintype.card R = J^4)
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ C : G → N → I × R → ℝ, FamilyTests ℓ C := by
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hj
  have : Nonempty I := Fintype.card_pos_iff.mp (hi.symm ▸ Nat.pow_pos hj')
  have : Nonempty R := Fintype.card_pos_iff.mp (hr.symm ▸ Nat.pow_pos hj')
  have : Nonempty N := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (scale_rows hj hn))
  exact family_exists G N I R (by rw [hi, hr]; exact scale_rows hj hn)
    (by rw [hg, hr]; exact scale_groups hj') hℓ

/-- The eventual version allows any admissible logarithmic weight. -/
theorem family_eventually : ∀ᶠ J : ℕ in atTop, ∀ n : ℕ, n^10 = J^111 →
    ∀ ℓ : ℝ, 1 + log ((J^7 : ℕ) : ℝ) ≤ ℓ →
    ∃ C : Fin (J^2) → Fin n → Fin (J^7) × Fin (J^4) → ℝ, FamilyTests ℓ C := by
  filter_upwards [eventually_ge_atTop (2^160 : ℕ)] with J hj n hn ℓ hl
  exact family_at_scale _ _ _ _ hj (Fintype.card_fin _) (by rwa [Fintype.card_fin])
    (Fintype.card_fin _) (Fintype.card_fin _) (by rwa [Fintype.card_fin])

/-- With J = 2^(40j) the finite conditions hold already at j = 4. -/
theorem family_dyadic (j : ℕ) (hj : 4 ≤ j) :
    let J := 2^(40*j)
    ∃ C : Fin (J^2) → Fin (2^(444*j)) → Fin (J^7) × Fin (J^4) → ℝ,
      FamilyTests (1 + (Nat.clog 2 (J^7) : ℝ)) C := by
  let J : ℕ := 2^(40*j)
  have hj' : 2^160 ≤ J := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : (2^(444*j) : ℕ)^10 = J^111 := by
    unfold J
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  refine family_at_scale _ _ _ _ hj' (Fintype.card_fin _) ?_ (Fintype.card_fin _)
    (Fintype.card_fin _) ?_
  · rw [Fintype.card_fin]
    exact hn
  · rw [Fintype.card_fin]
    exact add_le_add le_rfl (log_le_clog _ (by unfold J; positivity))

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.family_at_scale
#print axioms ExplicitRIP.SignTest.family_eventually
#print axioms ExplicitRIP.SignTest.family_dyadic
