import RipChoose

/-! # Integer selection of the base dimensions

The level is chosen from two bit lengths. At that level the longest allowed
extension fits the column budget, regardless of which dimension is prescribed.
All definitions below are executable and use only natural numbers.
-/

open Filter

namespace ExplicitRIP.RipSize.Algorithm

def level (x : ℕ) := (Nat.log 2 (Nat.log 2 x) - 21) / 448

def chooseE (D j t : ℕ) :=
  let s := increment D j
  ((t - (80*j*batch j + 520*j))/(960100*s)) * s

def exponent (D x : ℕ) := chooseE D (level x) (Nat.log 2 x)

variable {D j t x E : ℕ}

/-- No multiple larger than this quotient fits, including at exact powers of two. -/
theorem chooseE_max (hd : 0 < D) (hj : 0 < j) (he : increment D j ∣ E)
    (hf : colBits j E ≤ t) : E ≤ chooseE D j t := by
  obtain ⟨k,rfl⟩ := he
  let s := increment D j
  have hs : 0 < 960100*s := by unfold s increment batch; positivity
  rw [colBits, rowBits] at hf
  rw [Nat.mul_comm (increment D j) k]
  apply Nat.mul_le_mul_right
  rw [Nat.le_div_iff_mul_le hs]
  rw [show k * (960100*s) = 960100*(increment D j*k) by unfold s; ring]
  omega

theorem chooseE_spec (hD : 0 < D) (hd : D ≤ j) (ht : 2^(448*j+21) ≤ t) :
    minimum j ≤ chooseE D j t ∧ increment D j ∣ chooseE D j t ∧
      colBits j (chooseE D j t) ≤ t ∧ t+1 ≤ 960101*chooseE D j t := by
  obtain ⟨E,hE,he,hf,hg⟩ := choose_exponent hD hd ht
  have hm := chooseE_max hD (hD.trans_le hd) he hf
  refine ⟨hE.trans hm, dvd_mul_left _ _, ?_, hg.trans (Nat.mul_le_mul_left _ hm)⟩
  let s := increment D j
  let z := 80*j*batch j + 520*j
  have hw := Nat.div_mul_le_self (t-z) (960100*s)
  rw [show (t-z)/(960100*s)*(960100*s) = 960100*chooseE D j t by
    unfold chooseE z s; ring] at hw
  rw [colBits,rowBits] at hf ⊢
  unfold z at hw
  omega

/-- The exact choice is eventually valid above every fixed level. -/
theorem eventually_fit (hD : 0 < D) (a : ℕ) :
    ∀ᶠ x : ℕ in atTop, a ≤ level x ∧ Fit x (level x) (exponent D x) ∧
      minimum (level x) ≤ exponent D x ∧ increment D (level x) ∣ exponent D x := by
  let j₀ := max a D
  filter_upwards [eventually_ge_atTop (2^(2^(448*j₀+21)) : ℕ)] with x hx
  have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hx
  have ht' : 0 < Nat.log 2 x := lt_of_lt_of_le (by positivity) ht
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  have hj : j₀ ≤ level x := by unfold level; omega
  have hd := (le_max_right a D).trans hj
  have hlo : 2^(448*level x+21) ≤ Nat.log 2 x :=
    Nat.pow_le_of_le_log ht'.ne' (by unfold level; omega)
  have hup : Nat.log 2 x < 2^(448*level x+469) :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) ht'.ne').mp (by unfold level; omega)
  obtain ⟨hE,hs,hf,hg⟩ := chooseE_spec hD hd hlo
  exact ⟨(le_max_left a D).trans hj,⟨hx',hD.trans_le hd,hlo,hup,hf,hg⟩,hE,hs⟩

theorem eventually_base {C : ℝ} (h : BaseFamily D C) (hD : 0 < D) :
    ∀ᶠ x : ℕ in atTop, Fit x (level x) (exponent D x) ∧ BaseAt C (level x) (exponent D x) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_fit hD a] with x hx
  exact ⟨hx.2.1, ha _ hx.1 _ hx.2.2.1 hx.2.2.2⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.chooseE_max
#print axioms ExplicitRIP.RipSize.Algorithm.chooseE_spec
#print axioms ExplicitRIP.RipSize.Algorithm.eventually_fit
#print axioms ExplicitRIP.RipSize.Algorithm.eventually_base
