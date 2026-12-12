import BaseOrder

/-! # Input-size bounds for every column request

The estimates include all the small inputs. In particular the program
will need no literal specifying where the asymptotic RIP theorem starts.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.Schedule

abbrev J (n : ℕ) := Slow.level n
abbrev F (n : ℕ) := Slow.exponent multiplier n
abbrev U (n : ℕ) := colTensor (J n) (F n) n
abbrev M (n : ℕ) := Slow.rows multiplier n

theorem reserve {n : ℕ} (h : 0 < J n) : batch (J n)^100 ≤ Nat.log 2 n := by
  have he : 448*J n + 21 ≤ Nat.log 2 (Nat.log 2 (Nat.log 2 n)) := by
    unfold J Slow.level level at *
    omega
  have hn : Nat.log 2 (Nat.log 2 n) ≠ 0 := by
    intro hn
    rw [hn,Nat.log_zero_right] at he
    omega
  have hn' : Nat.log 2 n ≠ 0 := by
    intro ht
    simp [ht] at hn
  have hp := Nat.pow_le_of_le_log hn he
  rw [pow_add] at hp
  have hs := minimum_ge (J n)
  unfold minimum at hs
  rw [batch,← pow_mul]
  apply Nat.pow_le_of_le_log hn'
  omega

theorem width_le (n : ℕ) : batch (J n)^100 ≤ Nat.log 2 n + 1 := by
  by_cases h : J n = 0
  · rw [h]
    simp [batch]
  · exact (reserve (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)

private theorem overhead (n : ℕ) : 80*J n*batch (J n) + 520*J n ≤ Nat.log 2 n := by
  by_cases h : J n = 0
  · simp [h]
  have hj := Nat.pos_of_ne_zero h
  have hb : 600 ≤ batch (J n) :=
    le_trans (by decide : 600 ≤ 2^10) (Nat.pow_le_pow_right (by decide) (by omega))
  let B := batch (J n)
  have hs := batch_ge (J n)
  have hh : J n ≤ B^2 := hs.trans (Nat.le_self_pow (by decide) B)
  calc
    _ ≤ 80*B*B + 520*B^2 := Nat.add_le_add
      (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 80 hs)) (Nat.mul_le_mul_left 520 hh)
    _ = B^2 * 600 := by ring
    _ ≤ B^3 := by rw [pow_succ B 2]; exact Nat.mul_le_mul_left _ hb
    _ ≤ B^100 := Nat.pow_le_pow_right (batch_pos _) (by decide)
    _ ≤ _ := reserve hj

theorem fits (n : ℕ) : colBits (J n) (F n) ≤ Nat.log 2 n := by
  let s := increment multiplier (J n)
  let z := 80*J n*batch (J n) + 520*J n
  have ho : z ≤ Nat.log 2 n := overhead n
  have he : 960100*F n ≤ Nat.log 2 n - z := by
    have h := Nat.div_mul_le_self (Nat.log 2 n-z) (960100*s)
    rw [show (Nat.log 2 n-z)/(960100*s)*(960100*s) = 960100*F n by
      change _ = 960100 * (((Nat.log 2 n-z)/(960100*s))*s)
      ring] at h
    exact h
  unfold colBits rowBits
  unfold z at *
  omega

theorem finalBits (n : ℕ) :
    colBits (J n) (F n) + U n ≤ Nat.log 2 n + 2 := by
  have ht := fits n
  have hc : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  unfold U colTensor
  omega

theorem size_le {n v : ℕ} (h : v ≤ Nat.log 2 n + 2) : 2^v ≤ 4*(n+1) := by
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) h
  rw [pow_add, Nat.mul_comm] at hs
  exact hs.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_add_one _ _))

theorem rows_le (n : ℕ) : M n ≤ 4*(n+1) := by
  have h := finalBits n
  unfold colBits at h
  exact size_le (v := rowBits (J n) (F n) + U n + 2*J n) (by omega)

theorem order_le (n : ℕ) : Slow.order n ≤ 4*(n+1) := by
  have h := fits n
  unfold colBits rowBits at h
  exact size_le (v := 640077*F n) (by omega)

end ExplicitRIP.Bounded.Schedule

#print axioms ExplicitRIP.Bounded.Schedule.reserve
#print axioms ExplicitRIP.Bounded.Schedule.fits
#print axioms ExplicitRIP.Bounded.Schedule.rows_le
#print axioms ExplicitRIP.Bounded.Schedule.order_le
