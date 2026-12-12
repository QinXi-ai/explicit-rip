import RipAlgorithmSizes

/-! # Correspondence with the admissible dimensions in the construction

At a fixed level the construction permits every m divisible by the common
period above the rounded minimum. The integer selector takes a subset of
these choices, keeping an extra factor of 320000 in the lower bound on d.
-/

open Filter ExplicitRIP.Slope

namespace ExplicitRIP.RipSize.Algorithm

theorem sampler_formula (B : ℕ) : samplerM₂ B = (2 * 640000^2)^B * 3200000 := by
  rw [samplerM₂, samplerM₁, blockFactor, slopeSplit, mul_pow, ← pow_mul]

def period (j : ℕ) := Nat.lcm 6400 (Nat.lcm (b j * samplerM₁ 4459) (b j * multiplier))

theorem period_eq (j : ℕ) : period j = b j * multiplier := by
  have h₁ : samplerM₁ 4459 ∣ multiplier := dvd_mul_right _ _
  have h₂ : 6400 ∣ b j := dvd_mul_of_dvd_left (by decide : 6400 ∣ 3200000) (batch j)
  rw [period, Nat.lcm_eq_right (mul_dvd_mul_left _ h₁),
    Nat.lcm_eq_right (dvd_mul_of_dvd_left h₂ _)]

/-- The manuscript's rounded minimum at a fixed level. -/
def minDimension (j : ℕ) :=
  let w := period j * (80*j)
  period j * ((minimum j + w - 1)/w)

private lemma ceil_le {a b t : ℕ} (hb : 0 < b) (h : a ≤ b*t) : (a+b-1)/b ≤ t := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul, Nat.mul_comm t b]
  omega

variable {j E : ℕ}

theorem admissible_dimensions (a : Admissible j E) :
    period j ∣ m j E ∧ minDimension j ≤ m j E ∧
    320000 * minimum j ≤ d E ∧ 80*j*m j E = d E := by
  have hp : 0 < period j := by rw [period_eq]; exact Nat.mul_pos (b_pos j) (samplerM₂_pos _)
  have hd : 320000 * minimum j ≤ d E := Nat.mul_le_mul_left _ a.size
  have hd' : minimum j ≤ d E := (Nat.le_mul_of_pos_left _ (by decide : 0 < 320000)).trans hd
  have hm : period j ∣ m j E := by rw [period_eq]; exact a.m_dvd
  refine ⟨hm,?_,hd,a.field_degree⟩
  obtain ⟨t,ht⟩ := hm
  rw [ht]
  apply Nat.mul_le_mul_left
  apply ceil_le (Nat.mul_pos hp (Nat.mul_pos (by decide) a.pos))
  rw [mul_right_comm,← ht,mul_comm, a.field_degree]
  exact hd'

theorem eventual_parameters :
    ∀ᶠ x : ℕ in atTop, Admissible (level x) (exponent multiplier x) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp eventually_admissible
  filter_upwards [eventually_fit (D:=multiplier) (samplerM₂_pos _) a] with x hx
  exact ha _ hx.1 _ hx.2.2.1 hx.2.2.2

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.sampler_formula
#print axioms ExplicitRIP.RipSize.Algorithm.period_eq
#print axioms ExplicitRIP.RipSize.Algorithm.admissible_dimensions
#print axioms ExplicitRIP.RipSize.Algorithm.eventual_parameters
