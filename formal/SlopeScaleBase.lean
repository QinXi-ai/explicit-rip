import SlopePopularBase

/-!
# Parameters for one entropy-growth step

The two shifts have lengths l and l'. The explicit exponential error
rate pays for integer rounding, padding, and the three error summands.
-/

namespace ExplicitRIP.Slope
noncomputable section

def slopeGamma : ℝ := 1 / 320000
def slopeSigma : ℝ := slopeGamma / 32
def slopeInitial : ℝ := 3 * slopeGamma / 4

/-- A common lower bound on both length fractions and on the decay rate. -/
def slopeDecay (e : ℝ) := e * slopeSigma^2 / 1600

lemma slopeInitial_pos : 0 < slopeInitial := by norm_num [slopeInitial, slopeGamma]
lemma slopeSigma_pos : 0 < slopeSigma := by norm_num [slopeSigma, slopeGamma]

lemma slopeDecay_pos {e : ℝ} (he : 0 < e) : 0 < slopeDecay e := by
  have := slopeSigma_pos
  unfold slopeDecay
  positivity

/-- Admissible binary extension degrees. -/
structure SlopeDegree (m ν : ℕ) : Prop where
  hν : 1 < ν
  hpad : m ≤ 2 * ν
  hprime : ∀ p : ℕ, p.Prime → p ∣ ν → 4 / slopeInitial < (p : ℝ)

/-- Numerical data for one step, valid for every field of the stated order.
The final identities record the exact choices used in the construction. -/
structure StepScale (r e : ℝ) (C : ℕ) (c : ℝ) (m ν l l' N : ℕ) (W : ℝ) : Prop where
  hν : 1 < ν
  hpad : m ≤ 2 * ν
  hgap : 2 * ν ≤ m + C
  hshort : ν ≤ m
  hl : 0 < l
  hl' : 0 < l'
  hlu : l ≤ ν
  hlu' : l' ≤ ν
  hll : c * m ≤ (l : ℝ)
  hll' : c * m ≤ (l' : ℝ)
  sizes (F : Type) [Field F] [Fintype F] [CharP F 2]
      (hf : Fintype.card F = 2^ν) : FourListSizes F N W
  heavy : 1 ≤ (N : ℝ) * (2 : ℝ)^(-(r+e) * ν)
  error : (2 : ℝ)^(3*l + 2*l') * ((N : ℝ)^2/W + N) * (2 : ℝ)^(-r * m) +
      (2 * (2 : ℝ)^l' + 1) * (2 : ℝ)^(-slopeSigma * l) +
      2 * (2 : ℝ)^(-slopeSigma * l') ≤ (2 : ℝ)^(-c * m)
  degree : SlopeDegree m ν
  minimal : ∀ n : ℕ, SlopeDegree m n → ν ≤ n
  left_eq : l = ⌊e * m / 200⌋₊
  right_eq : l' = ⌊slopeSigma * l / 2⌋₊
  list_eq : N = ⌈(2 : ℝ)^((r + 21*e/20) * ν)⌉₊
  loss_eq : W = (2 : ℝ)^((11*e/5) * ν)

end
end ExplicitRIP.Slope
