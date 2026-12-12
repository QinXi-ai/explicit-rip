import ResizeAlgorithm

/-! # The slower choice of level for iterated-logarithm dimensions

Only the level selection uses the bit length in place of the requested
dimension. The base exponent still uses the full available bit budget.
-/

open Filter

namespace ExplicitRIP.RipSize.Algorithm.Slow

def level (x : ℕ) := Algorithm.level (Nat.log 2 x)

def exponent (D x : ℕ) := chooseE D (level x) (Nat.log 2 x)

def columns (D M : ℕ) :=
  let j := level M
  let E := exponent D M
  2^(colBits j E + rowTensor j E M)

def rows (D n : ℕ) :=
  let j := level n
  let E := exponent D n
  2^(rowBits j E + colTensor j E n + 2*j)

def byRows (D M : ℕ) (A : BaseSigns (level M) (exponent D M)) : Signs M (columns D M) :=
  resizeRows _ _ M A

def byColumns (D n : ℕ) (A : BaseSigns (level n) (exponent D n)) : Signs (rows D n) n :=
  resizeColumns _ _ n A

structure Fit (x j E : ℕ) : Prop where
  pos : 0 < x
  level : 0 < j
  bits : 0 < Nat.log 2 x
  large : 2^(448*j+21) ≤ Nat.log 2 (Nat.log 2 x)
  small : Nat.log 2 (Nat.log 2 x) < 2^(448*j+469)
  fits : colBits j E ≤ Nat.log 2 x
  tight : Nat.log 2 x + 1 ≤ 960101*E

variable {D x j E : ℕ}

theorem eventually_fit (hD : 0 < D) (a : ℕ) :
    ∀ᶠ x : ℕ in atTop, a ≤ level x ∧ Fit x (level x) (exponent D x) ∧
      minimum (level x) ≤ exponent D x ∧ increment D (level x) ∣ exponent D x := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Algorithm.eventually_fit hD (max a D))
  filter_upwards [eventually_ge_atTop (2^L : ℕ)] with x hx
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  obtain ⟨hj,hb,_,_⟩ := hL _ (Nat.le_log_of_pow_le (by decide : 1 < 2) hx)
  have hd := (le_max_right a D).trans hj
  have ht := hb.large.trans (Nat.log_le_self 2 (Nat.log 2 x))
  obtain ⟨hE,hd',hf,hg⟩ := chooseE_spec hD hd ht
  exact ⟨(le_max_left a D).trans hj,⟨hp,hb.level,hb.pos,hb.large,hb.small,hf,hg⟩,hE,hd'⟩

/-- Even after losing 28j bits, the resulting row count has logarithm
at least 2^(minimum j). The extra bit pays for the change of log base. -/
lemma Fit.margin (h : Fit x j E) : 2^(minimum j+1) + 28*j ≤ Nat.log 2 x := by
  have hl : minimum j * 2097152 ≤ Nat.log 2 (Nat.log 2 x) := by
    have hh := h.large
    rw [pow_add] at hh
    exact hh
  have hp : 0 < minimum j := by unfold minimum; positivity
  have ht : 2^(minimum j+2) ≤ Nat.log 2 x :=
    Nat.pow_le_of_le_log h.bits.ne' (by omega)
  have hj := (level_small j).trans (Nat.lt_two_pow_self (n:=minimum j)).le
  rw [pow_succ,pow_succ] at ht
  rw [pow_succ]
  omega

lemma Fit.bit_upper (h : Fit x j E) : Nat.log 2 x + 1 ≤ 2^(2^(448*j+469)) :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h.bits.ne').mp h.small

end ExplicitRIP.RipSize.Algorithm.Slow

#print axioms ExplicitRIP.RipSize.Algorithm.Slow.eventually_fit
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Fit.margin
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Fit.bit_upper
