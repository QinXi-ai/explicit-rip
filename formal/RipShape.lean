import RipChoose

/-! # Integer bounds for the final row and column counts -/

namespace ExplicitRIP.RipSize

/-- Common bounds for both resizing rules, using only integer arithmetic. -/
structure Shape (j E M n : ℕ) : Prop where
  lower : 2^(minimum j) ≤ M
  upper : M ≤ 2^(2^(448*j+469))
  sparse : M ≤ 2^(960101*E)
  left : M * 2^(28*j) ≤ 4*n
  right : n ≤ M * 2^(28*j)

variable {j E M n : ℕ}

lemma level_small (j : ℕ) : 28*j ≤ minimum j :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Shape.growth (h : Shape j E M n) : n ≤ M^2 := by
  rw [sq]
  exact h.right.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by decide) (level_small j)).trans h.lower))

private lemma extra_margin {m : ℕ} (h : Fit m j E) :
    minimum j + 28*j ≤ Nat.log 2 m := by
  have hl : minimum j * 2097152 ≤ Nat.log 2 m := by
    have ht := h.large
    rw [pow_add] at ht
    exact ht
  have hs := level_small j
  omega

/-- The largest dyadic tensor factor leaving at least 4^j copies. -/
theorem Fit.row_shape (h : Fit M j E) :
    ∃ u : ℕ, 2^(rowBits j E + u + 2*j) ≤ M ∧ Shape j E M (2^(colBits j E + u)) := by
  let t := Nat.log 2 M
  let u := t - (rowBits j E + 2*j)
  have hf := h.fits
  rw [colBits] at hf
  have ht : rowBits j E + u + 2*j = t := by unfold u t; omega
  have hn : 2^(colBits j E + u) = 2^t * 2^(28*j) := by
    rw [← pow_add, colBits]
    congr 1
    omega
  have hm : 2^t ≤ M := Nat.pow_log_le_self _ h.pos.ne'
  have hm' : M ≤ 2^(t+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  refine ⟨u, by rwa [ht], ?_⟩
  rw [hn]
  refine ⟨(Nat.pow_le_pow_right (by decide) (le_trans (Nat.le_add_right _ _) (extra_margin h))).trans hm,
    hm'.trans (Nat.pow_le_pow_right (by decide) h.small),
    hm'.trans (Nat.pow_le_pow_right (by decide) h.tight), ?_, Nat.mul_le_mul_right _ hm⟩
  rw [pow_succ'] at hm'
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma even_row (j E d : ℕ) : IsSquare ((2 : ℕ)^(rowBits j E + 2*d + 2*j)) := by
  let a := 480050*E + 40*j*batch j + 245*j + d + j
  have h : rowBits j E + 2*d + 2*j = a+a := by unfold rowBits a; ring
  rw [h, pow_add]
  exact ⟨_,rfl⟩

/-- Rounding up to an even tensor exponent costs at most two bits and
forces the final row count to be a perfect square. -/
theorem Fit.col_shape (h : Fit n j E) :
    ∃ u : ℕ, n ≤ 2^(colBits j E + u) ∧ IsSquare ((2 : ℕ)^(rowBits j E + u + 2*j)) ∧
      Shape j E (2^(rowBits j E + u + 2*j)) n := by
  let t := Nat.log 2 n
  let d := (t - colBits j E)/2 + 1
  let u := 2*d
  let a := rowBits j E + u + 2*j
  have hf : colBits j E ≤ t := h.fits
  have h₁ : t + 1 ≤ colBits j E + u := by unfold u d; omega
  have h₂ : colBits j E + u ≤ t + 2 := by unfold u d; omega
  have he : a + 28*j = colBits j E + u := by unfold a colBits; omega
  have ht : a ≤ t := by have := h.level; omega
  have hl : minimum j ≤ a := by
    have : minimum j + 28*j ≤ t := extra_margin h
    omega
  have hn : 2^t ≤ n := Nat.pow_log_le_self _ h.pos.ne'
  have hn' : n ≤ 2^(colBits j E + u) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans (Nat.pow_le_pow_right (by decide) h₁)
  refine ⟨u, hn', even_row j E d, Nat.pow_le_pow_right (by decide) hl,
    Nat.pow_le_pow_right (by decide) (ht.trans h.small.le),
    Nat.pow_le_pow_right (by decide) (ht.trans (Nat.le_succ _ |>.trans h.tight)), ?_, ?_⟩
  · rw [← pow_add, he]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) h₂).trans ?_
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ hn
  · rwa [← pow_add, he]

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Fit.row_shape
#print axioms ExplicitRIP.RipSize.Fit.col_shape
