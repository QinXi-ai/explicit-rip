import SlowResizeFit

/-! # Integer bounds on the slow row and column dimensions -/

namespace ExplicitRIP.RipSize.Algorithm.Slow

structure Shape (j E M n : ℕ) : Prop where
  lower : 2^(2^(minimum j+1)) ≤ M
  upper : M ≤ 2^(2^(2^(448*j+469)))
  sparse : M ≤ 2^(960101*E)
  left : M * 2^(28*j) ≤ 4*n
  right : n ≤ M * 2^(28*j)

variable {j E M n : ℕ}

theorem Shape.growth (h : Shape j E M n) : n ≤ M^2 := by
  have hl := (level_small j).trans (Nat.lt_two_pow_self (n:=minimum j)).le
  have he : 28*j ≤ 2^(minimum j+1) := hl.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [sq]
  exact h.right.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) he).trans h.lower))

lemma rowTensor_eq (h : Fit M j E) :
    rowBits j E + rowTensor j E M + 2*j = Nat.log 2 M := by
  have hf := h.fits
  rw [colBits] at hf
  unfold rowTensor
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
  have hm := Nat.pow_log_le_self 2 h.pos.ne'
  have hm' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hL := (Nat.le_add_right _ _).trans h.margin
  rw [hn,he]
  refine ⟨hm,(Nat.pow_le_pow_right (by decide) hL).trans hm,
    hm'.le.trans (Nat.pow_le_pow_right (by decide) h.bit_upper),
    hm'.le.trans (Nat.pow_le_pow_right (by decide) h.tight),?_, Nat.mul_le_mul_right _ hm⟩
  rw [pow_succ'] at hm'
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem col_shape (h : Fit n j E) :
    n ≤ 2^(colBits j E + colTensor j E n) ∧
      IsSquare ((2 : ℕ)^(rowBits j E + colTensor j E n + 2*j)) ∧
      Shape j E (2^(rowBits j E + colTensor j E n + 2*j)) n := by
  let a := rowBits j E + colTensor j E n + 2*j
  have hn : n ≤ 2^(colBits j E + colTensor j E n) := (colTensor_min _ _ _ _).mpr le_rfl
  have he : a + 28*j = colBits j E + colTensor j E n := by unfold a colBits; omega
  have h₂ := Nat.log_le_clog 2 n
  have h₃ := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hf := h.fits
  have hj := h.level
  have hm := h.margin
  have hsize : 2^(minimum j+1) ≤ a ∧ a ≤ Nat.log 2 n ∧ a + 28*j ≤ Nat.log 2 n + 2 := by
    unfold colTensor at he
    omega
  obtain ⟨hl,ht,hh⟩ := hsize
  refine ⟨hn, ?_, Nat.pow_le_pow_right (by decide) hl,
    Nat.pow_le_pow_right (by decide) (ht.trans ((Nat.le_succ _).trans h.bit_upper)),
    Nat.pow_le_pow_right (by decide) (ht.trans ((Nat.le_succ _).trans h.tight)), ?_, ?_⟩
  · let w := 480050*E + 40*j*batch j + 245*j + (Nat.clog 2 n - colBits j E + 1)/2 + j
    change IsSquare ((2 : ℕ)^a)
    rw [show a = w + w by unfold a rowBits colTensor w; ring,pow_add]
    exact ⟨_,rfl⟩
  · rw [← pow_add]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.pos.ne')
  · rwa [← pow_add,he]

end ExplicitRIP.RipSize.Algorithm.Slow

#print axioms ExplicitRIP.RipSize.Algorithm.Slow.Shape.growth
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.row_shape
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.col_shape
