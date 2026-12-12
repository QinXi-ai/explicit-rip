import SignAlgorithmBudget

/-! # A common exponential envelope and the remaining space below the base exponent -/

namespace ExplicitRIP.RipSize.Algorithm.FrameCost

private lemma power_product {a b l r s : ℕ} (ha : a ≤ 2^l) (hb : b ≤ 2^r)
    (he : l+r ≤ s) : a*b ≤ 2^s := by
  refine (Nat.mul_le_mul ha hb).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

private lemma power_sum {a b l r s : ℕ} (ha : a ≤ 2^l) (hb : b ≤ 2^r)
    (hl : l ≤ r) (hr : r+1 ≤ s) : a+b ≤ 2^s := by
  refine (Nat.add_le_add (ha.trans (Nat.pow_le_pow_right (by decide) hl)) hb).trans ?_
  rw [← two_mul,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hr

lemma setup_bound (j : ℕ) : setup j ≤ 2^(284 * batch j^11) := by
  have hm : 0 < mF j := by rw [m_eq]; exact Nat.pow_pos (batch_pos j)
  have hm' : mF j ≤ 2^mF j := Nat.lt_two_pow_self.le
  have hJ : batch j ≤ 2^mF j := by
    apply le_trans _ hm'
    rw [m_eq]
    exact Nat.le_self_pow (by decide) _
  have hp (k : ℕ) : batch j ^ k ≤ 2^(k*mF j) := by
    rw [mul_comm k, pow_mul]
    exact Nat.pow_le_pow_left hJ _
  have hQ : Q j ≤ 2^(2*mF j) := hp 2
  have hN : NF j ≤ 2^(12*mF j) := (n_le j).trans (hp 12)
  have h₁ : firstVisits j ≤ 2^(4*mF j) := by
    refine (firstVisits_bound j).trans (Nat.pow_le_pow_right (by decide) ?_)
    rw [m_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (batch_pos j) (by decide))
  have h₂ : gramVisits j ^ 2 ≤ 2^(260*mF j) := by
    rw [sq]
    exact power_product (gramVisits_bound j) (gramVisits_bound j) (by omega)
  have h₃ : Q j * maskVisits j ≤ 2^(266*mF j) := power_product hQ (maskVisits_bound j) (by omega)
  have h₄ : gramVisits j ^ 2 + Q j * maskVisits j ≤ 2^(267*mF j) :=
    power_sum h₂ h₃ (by omega) (by omega)
  have h₅ : 2*Q j*NF j*mF j ≤ 2^(16*mF j) :=
    power_product (power_product (power_product (show 2 ≤ (2:ℕ)^1 by decide) hQ le_rfl)
      hN le_rfl) hm' (by omega)
  have h₆ : 2*Q j*NF j*mF j * (gramVisits j ^ 2 + Q j * maskVisits j) ≤ 2^(283*mF j) :=
    power_product h₅ h₄ (by omega)
  rw [← m_eq]
  exact power_sum h₁ h₆ (by omega) (by omega)

lemma room {j E : ℕ} (hj : 2 ≤ j) (hE : minimum j ≤ E) :
    284 * batch j ^ 11 ≤ E := by
  refine le_trans ?_ hE
  have hh : 284 ≤ (2:ℕ)^(8*j) :=
    le_trans (by decide : 284 ≤ (2:ℕ)^16) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [batch,← pow_mul,minimum]
  exact power_product hh le_rfl (by omega)

theorem setup_le {j E : ℕ} (hj : 2 ≤ j) (hE : minimum j ≤ E) :
    setup j ≤ 2^E :=
  (setup_bound j).trans (Nat.pow_le_pow_right (by decide) (room hj hE))

end ExplicitRIP.RipSize.Algorithm.FrameCost

#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.setup_bound
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.room
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.setup_le
