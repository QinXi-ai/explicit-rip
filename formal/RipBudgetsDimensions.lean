import RipScale
import SlopeOutputBounds

/-! # Common integral parameters for the base construction -/

open ExplicitRIP.Slope

namespace ExplicitRIP.RipSize
noncomputable section

def Q (j : ℕ) := batch j ^ 2
def K (j : ℕ) := batch j ^ 2
def L (j : ℕ) := batch j ^ 7
def h (j : ℕ) : ℕ := 2^(46*j)
def rF (j : ℕ) := batch j ^ 4
def mF (j : ℕ) := L j * rF j
def NF (j : ℕ) : ℕ := 2^(444*j)
def T₀ (j : ℕ) := h j * K j ^ batch j * NF j
def R (j : ℕ) := K j ^ (batch j - 1) * rF j
def b (j : ℕ) := samplerB (batch j)

def d (E : ℕ) := 320000 * E
def q (E : ℕ) : ℕ := 2^(d E)
def T (E : ℕ) : ℕ := 2^(100*E)
def m (j E : ℕ) := 4000 * (E/j)
def n₀ (j E : ℕ) := E / (10 * batch j)
def H₁ (j E : ℕ) : ℕ := 2^(n₀ j E / samplerM₁ 4459)
def H₂ (j E : ℕ) : ℕ := 2^(n₀ j E / samplerM₂ 4459)

def G (j : ℕ) := Q j * K j * L j
def Z (j E : ℕ) := H₁ j E * H₂ j E
def A (j E : ℕ) := G j * Z j E ^ 2
def U (j E : ℕ) : ℕ := 2^(n₀ j E)
def W (j E : ℕ) := U j E ^ batch j
def heavyMax (E : ℕ) : ℕ := 2^(319997*E+1)
def pop (E : ℕ) : ℕ := 2^(2*E)
def slot (E : ℕ) : ℝ := 2^(4*E)
def δ (E : ℕ) : ℝ := 1 / 2^(5*E)
def cutoff (E : ℕ) : ℝ := (T E : ℝ)^3200 * (T E : ℝ)^(80/100 : ℝ)
def R₀ (j E : ℕ) : ℕ := ⌈atom slopeGamma (n₀ j E) * U j E⌉₊

lemma batch_pos (j : ℕ) : 0 < batch j := by unfold batch; positivity

lemma Q_bits (j : ℕ) : Q j = 2^(80*j) := by
  rw [Q, batch, ← pow_mul]; congr 1; omega

lemma K_bits (j : ℕ) : K j = 2^(80*j) := Q_bits j

lemma L_bits (j : ℕ) : L j = 2^(280*j) := by
  rw [L, batch, ← pow_mul]; congr 1; omega

lemma rF_bits (j : ℕ) : rF j = 2^(160*j) := by
  rw [rF, batch, ← pow_mul]; congr 1; omega

lemma G_bits (j : ℕ) : G j = 2^(440*j) := by
  rw [G, Q_bits, K_bits, L_bits, ← pow_add, ← pow_add]; congr 1; omega

lemma T₀_bits (j : ℕ) : T₀ j = 2^(80*j*batch j + 490*j) := by
  rw [T₀, h, K_bits, NF, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega

lemma q_eq (E : ℕ) : q E = T E ^ 3200 := by
  rw [q, d, T, ← pow_mul]; congr 1; omega

lemma NF_size (j : ℕ) : NF j ^ 10 = batch j ^ 111 := by
  rw [NF, batch, ← pow_mul, ← pow_mul]; congr 1; omega

lemma h_size (j : ℕ) : h j ^ 20 = batch j ^ 23 := by
  rw [h, batch, ← pow_mul, ← pow_mul]; congr 1; omega

lemma rows (j E : ℕ) : T₀ j * q E ^ 3 * T E = 2^rowBits j E := by
  rw [T₀_bits, q, d, T, ← pow_mul, ← pow_add, ← pow_add, rowBits]; congr 1; omega

lemma frame_ratio (j : ℕ) : G j * R j = T₀ j * 2^(30*j) := by
  have hK : K j * K j ^ (batch j - 1) = K j ^ batch j := by
    rw [← pow_succ', Nat.sub_add_cancel (batch_pos j)]
  rw [G, R, show Q j * K j * L j * (K j ^ (batch j - 1) * rF j) =
      Q j * L j * rF j * (K j * K j ^ (batch j - 1)) by ring,
    hK, T₀_bits, Q_bits, K_bits, L_bits, rF_bits, ← pow_mul, ← pow_add,
    ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

lemma cols (j E : ℕ) : G j * R j * q E ^ 3 * T E = 2^colBits j E := by
  rw [frame_ratio, colBits, pow_add, ← rows]
  ring

lemma baseK_eq (E : ℕ) : baseK E = q E ^ 2 * 2^(77*E) := by
  rw [baseK, q, d, ← pow_mul, ← pow_add]; congr 1; omega

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.rows
#print axioms ExplicitRIP.RipSize.cols
#print axioms ExplicitRIP.RipSize.baseK_eq
