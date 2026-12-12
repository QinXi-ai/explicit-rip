import ResizeAlgorithmBase
import RipTensor
import SignAlgorithmWalsh

/-! # A single Walsh bit and the dyadic tensor on integer indices -/

open ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.RipSize.Algorithm

/-- Coordinates ordered from least to most significant. -/
def dyadicBits (u : ℕ) : Fin (2^u) ≃ (Fin u → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

def walshBit {u : ℕ} (x y : Fin (2^u)) : Bool :=
  decide (walshInt (dyadicBits u) x y = 1)

lemma walshBit_eq {u : ℕ} (x y : Fin (2^u)) :
    (SignList.walsh (dyadicBits u) x y : ℂ) = entry (2^u) (walshBit x y) := by
  have h := walshInt_abs (dyadicBits u) x y
  rw [walshInt_normalized,Fintype.card_fin]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with he|he
  · have hp : walshInt (dyadicBits u) x y = 1 := by exact_mod_cast he
    simp [entry,walshBit,hp]
  · have hp : walshInt (dyadicBits u) x y = -1 := by exact_mod_cast he
    norm_num [entry,walshBit,hp,div_eq_mul_inv]

lemma entry_mul (m n : ℕ) (a b : Bool) :
    entry m a * entry n b = entry (m*n) (a == b) := by
  simp only [entry,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul,mul_inv]
  cases a <;> cases b <;> simp

/-- The high u bits select Walsh coordinates and the low b bits
select the original row or column. -/
def splitIndex (u b : ℕ) : Fin (2^(b+u)) ≃ Fin (2^u) × Fin (2^b) :=
  (finCongr ((pow_add 2 b u).trans (mul_comm _ _))).trans finProdFinEquiv.symm

lemma splitIndex_values (u b : ℕ) (x : Fin (2^(b+u))) :
    ((splitIndex u b x).1.val,(splitIndex u b x).2.val) = (x.val / 2^b,x.val % 2^b) := rfl

variable {a b k : ℕ} {δ : ℝ}

def enlargeSigns (u : ℕ) (A : Signs (2^a) (2^b)) : Signs (2^(a+u)) (2^(b+u)) :=
  fun i c ↦
    let r := splitIndex u a i
    let j := splitIndex u b c
    walshBit j.1 r.1 == A r.2 j.2

theorem enlargeSigns_rip (u : ℕ) {A : Signs (2^a) (2^b)} (h : FlatRIP (normalize A) k δ) :
    FlatRIP (normalize (enlargeSigns u A)) k δ := by
  have hr := ((h.tensor (SignList.walsh_flat (dyadicBits u))).reindex_rows
    (splitIndex u a)).restrict (splitIndex u b).toEmbedding
  have he : (fun i c ↦ FlatRIP.walshTensor (SignList.walsh (dyadicBits u))
      (normalize A) (splitIndex u a i) (splitIndex u b c)) = normalize (enlargeSigns u A) := by
    funext i c
    simp only [FlatRIP.walshTensor,walshBit_eq,normalize,enlargeSigns,entry_mul]
    rw [mul_comm (2^u),← pow_add]
  rw [← he]
  exact hr

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.walshBit_eq
#print axioms ExplicitRIP.RipSize.Algorithm.splitIndex_values
#print axioms ExplicitRIP.RipSize.Algorithm.enlargeSigns_rip
