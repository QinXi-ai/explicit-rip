import BitStatement

/-! # Truncating an exact dyadic entry without constructing a large integer

For w ≤ p there is exactly one set bit, of index p - w. For w > p
all bits vanish and the bound on the absolute error is strict.
-/

namespace ExplicitRIP.Statement

def magnitude (w p : ℕ) (k : Fin (p+1)) : Bool := decide (w+k.val = p)

theorem approximation_error (w p : ℕ) (s : Bool) :
    ‖approximation p s (magnitude w p) -
      (if s then ((2:ℂ)^w)⁻¹ else -((2:ℂ)^w)⁻¹)‖ < ((2:ℝ)^p)⁻¹ := by
  unfold approximation
  by_cases h : w ≤ p
  · let i : Fin (p+1) := ⟨p-w,by omega⟩
    have hi : w+i.val = p := Nat.add_sub_of_le h
    have hsum : (∑ k : Fin (p+1), if magnitude w p k then (2:ℂ)^k.val else 0) =
        (2:ℂ)^i.val := by
      rw [Fintype.sum_eq_single i]
      · simp [magnitude, hi]
      · intro k hk
        have he : w + k.val ≠ p := fun e ↦ hk (Fin.ext (by omega))
        simp [magnitude, he]
    have he : (2:ℂ)^p = (2:ℂ)^w * (2:ℂ)^i.val := by rw [← pow_add, hi]
    have he' : (2:ℂ)^i.val / (2:ℂ)^p = ((2:ℂ)^w)⁻¹ := by
      rw [he]
      field_simp
    cases s <;> simp [hsum, neg_div, he']
  · have hz : ∀ k, magnitude w p k = false := by
      intro k
      simp [magnitude, show w+k.val ≠ p by omega]
    have hlt : ((2:ℝ)^w)⁻¹ < ((2:ℝ)^p)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr
        (pow_lt_pow_right₀ (by norm_num) (by omega))
    cases s <;> simpa [hz, norm_pow] using hlt

theorem numeric_count {m n : ℕ} (h : m ≤ 4*(n+1)) (a p : ℕ) :
    (m*n+3+(p+1)) * (n+p+2)^a ≤ (n+p+2)^(a+4) := by
  have hm := Nat.mul_le_mul_right n h
  have hs : 4 ≤ (n+p+2)^2 := Nat.pow_le_pow_left (show 2 ≤ n+p+2 by omega) 2
  have hc : m*n+3+(p+1) ≤ (n+p+2)^4 := by
    calc
      _ ≤ 4*(n+p+2)^2 := by nlinarith
      _ ≤ (n+p+2)^2*(n+p+2)^2 := Nat.mul_le_mul_right _ hs
      _ = (n+p+2)^4 := by ring
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hc

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.approximation_error
#print axioms ExplicitRIP.Statement.numeric_count
