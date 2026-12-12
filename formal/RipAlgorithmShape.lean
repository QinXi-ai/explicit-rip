import RipAlgorithmFit
import RipShape

/-! # Exact tensor sizes for prescribed rows and columns -/

namespace ExplicitRIP.RipSize.Algorithm

/-- The exponent of the largest dyadic tensor that leaves at least 4^j copies. -/
def rowTensor (j E M : ℕ) := Nat.log 2 M - (rowBits j E + 2*j)

/-- The exponent of the smallest power of four covering the input columns.
In particular, the input is unchanged if the ratio is already a power of four. -/
def colTensor (j E n : ℕ) := 2*((Nat.clog 2 n - colBits j E + 1)/2)

def columns (D M : ℕ) :=
  let j := level M
  let E := exponent D M
  2^(colBits j E + rowTensor j E M)

def rows (D n : ℕ) :=
  let j := level n
  let E := exponent D n
  2^(rowBits j E + colTensor j E n + 2*j)

variable {j E M n : ℕ}

lemma rowTensor_eq (h : Fit M j E) :
    rowBits j E + rowTensor j E M + 2*j = Nat.log 2 M := by
  have hf := h.fits
  rw [colBits] at hf
  unfold rowTensor
  omega

lemma rowTensor_max (h : Fit M j E) (u : ℕ) :
    2^(rowBits j E + u + 2*j) ≤ M ↔ u ≤ rowTensor j E M := by
  rw [← Nat.le_log_iff_pow_le (by decide : 1 < 2) h.pos.ne', ← rowTensor_eq h]
  omega

lemma row_copies (h : Fit M j E) :
    4^j ≤ M / 2^(rowBits j E + rowTensor j E M) ∧
      M / 2^(rowBits j E + rowTensor j E M) < 2*4^j := by
  rw [Nat.le_div_iff_mul_le (by positivity),Nat.div_lt_iff_lt_mul (by positivity),
    show (4:ℕ)^j = 2^(2*j) from (pow_mul 2 2 j).symm, mul_assoc, mul_comm (2^(2*j)),
    ← pow_add,rowTensor_eq h]
  rw [← pow_succ']
  exact ⟨Nat.pow_log_le_self _ h.pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) M⟩

theorem row_shape (h : Fit M j E) :
    2^(rowBits j E + rowTensor j E M + 2*j) ≤ M ∧
      Shape j E M (2^(colBits j E + rowTensor j E M)) := by
  have he := rowTensor_eq h
  have hn : 2^(colBits j E + rowTensor j E M) = 2^(Nat.log 2 M) * 2^(28*j) := by
    rw [← pow_add, colBits]
    congr 1
    omega
  obtain ⟨_,_,s⟩ := h.row_shape
  have hm := Nat.pow_log_le_self 2 h.pos.ne'
  have hm' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  rw [hn,he]
  refine ⟨hm, s.lower, s.upper, s.sparse, ?_, Nat.mul_le_mul_right _ hm⟩
  rw [pow_succ'] at hm'
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma colTensor_min (j E n v : ℕ) :
    n ≤ 2^(colBits j E + 2*v) ↔ colTensor j E n ≤ 2*v := by
  rw [← Nat.clog_le_iff_le_pow (by decide : 1 < 2), colTensor]
  omega

lemma colTensor_exact (j E v : ℕ) :
    colTensor j E (2^(colBits j E + 2*v)) = 2*v := by
  rw [colTensor,Nat.clog_pow 2 _ (by decide : 1 < 2)]
  omega

lemma colTensor_strict (h : Fit n j E) :
    2^(colBits j E + colTensor j E n) < 4*n := by
  let v := (Nat.clog 2 n - colBits j E + 1)/2
  by_cases hv : v = 0
  · have hu : colTensor j E n = 0 := by change 2*v = 0; rw [hv,mul_zero]
    rw [hu,add_zero]
    have ht := (Nat.pow_le_of_le_log h.pos.ne' h.fits)
    have hp := h.pos
    omega
  have hn : ¬ n ≤ 2^(colBits j E + 2*(v-1)) := by
    rw [colTensor_min,show colTensor j E n = 2*v from rfl]
    omega
  rw [show colBits j E + colTensor j E n = 2 + (colBits j E + 2*(v-1)) by
    change colBits j E + 2*v = _
    omega, pow_add]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_not_ge hn) (by decide)

theorem col_shape (h : Fit n j E) :
    n ≤ 2^(colBits j E + colTensor j E n) ∧
      IsSquare ((2 : ℕ)^(rowBits j E + colTensor j E n + 2*j)) ∧
      Shape j E (2^(rowBits j E + colTensor j E n + 2*j)) n := by
  let a := rowBits j E + colTensor j E n + 2*j
  have hn : n ≤ 2^(colBits j E + colTensor j E n) := (colTensor_min _ _ _ _).mpr le_rfl
  have he : a + 28*j = colBits j E + colTensor j E n := by unfold a colBits; omega
  have ht : a ≤ Nat.log 2 n := by
    have hf := h.fits
    have h₁ := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
    have hj := h.level
    unfold colTensor at he
    omega
  have hl : minimum j ≤ a := by
    have hf := h.fits
    have h₁ : minimum j * 2097152 ≤ Nat.log 2 n := by
      have hh := h.large
      rw [pow_add] at hh
      exact hh
    have h₂ := Nat.log_le_clog 2 n
    have h₃ := level_small j
    unfold colTensor at he
    omega
  refine ⟨hn, ?_, Nat.pow_le_pow_right (by decide) hl,
    Nat.pow_le_pow_right (by decide) (ht.trans h.small.le),
    Nat.pow_le_pow_right (by decide) (ht.trans (Nat.le_succ _ |>.trans h.tight)), ?_, ?_⟩
  · let w := 480050*E + 40*j*batch j + 245*j + (Nat.clog 2 n - colBits j E + 1)/2 + j
    change IsSquare ((2 : ℕ)^a)
    rw [show a = w + w by unfold a rowBits colTensor w; ring,pow_add]
    exact ⟨_,rfl⟩
  · rw [← pow_add, he]
    exact (colTensor_strict h).le
  · rwa [← pow_add, he]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.rowTensor_max
#print axioms ExplicitRIP.RipSize.Algorithm.row_copies
#print axioms ExplicitRIP.RipSize.Algorithm.row_shape
#print axioms ExplicitRIP.RipSize.Algorithm.colTensor_min
#print axioms ExplicitRIP.RipSize.Algorithm.colTensor_exact
#print axioms ExplicitRIP.RipSize.Algorithm.colTensor_strict
#print axioms ExplicitRIP.RipSize.Algorithm.col_shape
