import KernelActual
import SlowResizeFit

/-! # Uniform additive errors in the binary exponents of rows and kernel support -/

namespace ExplicitRIP.RipSize.KernelRate

open ExplicitRIP.RipSize.Algorithm

def allowance (j : ℕ) := 2^(42*j+30)

structure Band (j E c n : ℕ) : Prop where
  lower : 2^(c*E) ≤ n
  upper : n ≤ 2^(c*E + allowance j)

variable {D j E x : ℕ}

lemma small (j : ℕ) : j * allowance j ≤ minimum j := by
  rcases Nat.eq_zero_or_pos j with h|h
  · simp [h]
  refine (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le).trans ?_
  rw [allowance,minimum,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma overhead (hd : D ≤ j) :
    80*j*batch j + 520*j + 960100*increment D j ≤ allowance j := by
  have hu : j ≤ 2^j := Nat.lt_two_pow_self.le
  have hd' := hd.trans hu
  have hp : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hb : 1 ≤ batch j := Nat.one_le_pow _ _ (by decide)
  have he : 2^j * 2^j * batch j = 2^(42*j) := by
    rw [batch,← pow_add,← pow_add]
    congr 1
    omega
  have h₁ : D*j*batch j ≤ 2^(42*j) := by rw [← he]; gcongr
  have h₂ : j*batch j ≤ 2^(42*j) := by
    rw [← he]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.le_mul_of_pos_left _ hp))
  have h₃ : j ≤ 2^(42*j) := (Nat.le_mul_of_pos_right _ hb).trans h₂
  rw [allowance,pow_add]
  unfold increment
  linarith only [h₁,h₂,h₃]

lemma base (j E : ℕ) : Band j E 960100 (2^rowBits j E) := by
  have hh := overhead (D:=0) (Nat.zero_le j)
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> unfold rowBits <;> omega

lemma kernel (j E : ℕ) : Band j E 640100 (kernelK j E) := by
  have ht : 1 ≤ T₀ j := by rw [T₀_bits]; exact Nat.one_le_pow _ _ (by decide)
  have he : q E^2*T E = 2^(640100*E) := by
    rw [q,d,T,← pow_mul,← pow_add]
    congr 1
    omega
  have hw : T₀ j ≤ 2^allowance j := by
    have hh := overhead (D:=0) (Nat.zero_le j)
    rw [T₀_bits]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · rw [kernelK,Nat.le_div_iff_mul_le (by decide),mul_assoc,he,mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [kernelK,mul_assoc,he,pow_add]
    apply Nat.div_le_of_le_mul
    rw [mul_comm (2^(640100*E)),← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The next admissible exponent fails the column budget, so the gap
to the actual input bit length is at most one increment plus overhead. -/
lemma selected (hD : 0 < D) (hd : D ≤ j) (hx : 0 < x)
    (he : E = chooseE D j (Nat.log 2 x))
    (hm : increment D j ∣ E) (hf : colBits j E ≤ Nat.log 2 x) :
    Band j E 960100 x ∧
    Band j E 960100 (2^(rowBits j E + colTensor j E x + 2*j)) := by
  have hj := hD.trans_le hd
  have hs : 0 < increment D j := by unfold increment batch; positivity
  have hnext : Nat.log 2 x < colBits j (E+increment D j) := by
    by_contra! h
    have hu := chooseE_max hD hj (dvd_add hm (dvd_refl _)) h
    omega
  have hu : x ≤ 2^(960100*E + allowance j) := by
    refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le.trans
      (Nat.pow_le_pow_right (by decide) ?_)
    have hh := overhead hd
    rw [colBits,rowBits,Nat.mul_add] at hnext
    omega
  have hl : rowBits j E ≤ Nat.log 2 x := (Nat.le_add_right _ _).trans hf
  have ht : rowBits j E + colTensor j E x + 2*j ≤ Nat.log 2 x := by
    have h₁ := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
    unfold colTensor
    rw [colBits] at hf ⊢
    omega
  exact ⟨⟨(base j E).lower.trans (Nat.pow_le_of_le_log hx.ne' hl),hu⟩,
    ⟨(base j E).lower.trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (Nat.pow_le_of_le_log hx.ne' ht).trans hu⟩⟩

end ExplicitRIP.RipSize.KernelRate

#print axioms ExplicitRIP.RipSize.KernelRate.small
#print axioms ExplicitRIP.RipSize.KernelRate.base
#print axioms ExplicitRIP.RipSize.KernelRate.kernel
#print axioms ExplicitRIP.RipSize.KernelRate.selected
