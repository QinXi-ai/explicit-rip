import RipScale
import RipStack
import RipTensor

/-! # Resizing one base instance using powers of two -/

namespace ExplicitRIP.FlatRIP
noncomputable section

variable {M N : Type} [Fintype M] [Nonempty M] [Fintype N]
  {Ψ : M → N → ℂ} {k : ℕ} {δ : ℝ}

theorem stack_to_rows (h : FlatRIP Ψ k δ) {m n : ℕ} (hm : Fintype.card M ≤ m)
    (hn : n ≤ Fintype.card N) :
    ∃ A : Fin m → Fin n → ℂ, FlatRIP A k (δ + (1+δ)/((m / Fintype.card M : ℕ) : ℝ)) := by
  let p := m / Fintype.card M
  let r := m % Fintype.card M
  have hp : 0 < p := Nat.div_pos hm Fintype.card_pos
  have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin r) (β := M)
    (by rw [Fintype.card_fin]; exact (Nat.mod_lt _ Fintype.card_pos).le)
  have h' := h.stack_partial (Fin p) e
  rw [Fintype.card_fin] at h'
  exact h'.to_fin (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_add_mod' _ _) hn

end
end ExplicitRIP.FlatRIP

namespace ExplicitRIP.RipSize
noncomputable section

variable {C : ℝ} {j E : ℕ}

private lemma stack_error (hC : 0 ≤ C) {p : ℕ} (hp : 4^j ≤ p) :
    C / (4 : ℝ)^j + (1 + C/(4 : ℝ)^j)/p ≤ (2*C+1)/(4 : ℝ)^j := by
  have hp' : (4 : ℝ)^j ≤ p := by exact_mod_cast hp
  have he : C / (4 : ℝ)^j ≤ C := div_le_self hC (one_le_pow₀ (by norm_num))
  calc
    _ ≤ C / (4 : ℝ)^j + (1 + C)/(4 : ℝ)^j := by gcongr
    _ = _ := by ring

/-- Choose enough complete copies for the prescribed error, then use a partial
copy for the remaining rows. -/
theorem BaseAt.expand_rows (h : BaseAt C j E) (hC : 0 ≤ C) (u : ℕ) {m : ℕ}
    (hm : 2^(rowBits j E + u + 2*j) ≤ m) :
    ∃ A : Fin m → Fin (2^(colBits j E + u)) → ℂ,
      FlatRIP A (baseK E) ((2*C+1)/(4 : ℝ)^j) := by
  obtain ⟨Ψ,hΨ⟩ := h
  obtain ⟨B,hB⟩ := hΨ.enlarge u
  let M := Fin (2^u) × Fin (2^rowBits j E)
  have hM : Fintype.card M = 2^(rowBits j E + u) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add, mul_comm]
  have hm' : Fintype.card M ≤ m := by
    rw [hM]
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans hm
  have hp : 4^j ≤ m / Fintype.card M := by
    rw [Nat.le_div_iff_mul_le (by rw [hM]; positivity), hM, mul_comm,
      show (4:ℕ)^j = 2^(2*j) from (pow_mul 2 2 j).symm, ← pow_add]
    exact hm
  obtain ⟨A,hA⟩ := hB.stack_to_rows hm'
    (n := 2^(colBits j E + u)) (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add, mul_comm])
  exact ⟨A, hA.mono le_rfl (stack_error hC hp)⟩

/-- Truncating the enlarged column set and stacking complete copies introduces
no additional error. -/
theorem BaseAt.expand_cols (h : BaseAt C j E) (u : ℕ) {n : ℕ}
    (hn : n ≤ 2^(colBits j E + u)) :
    ∃ A : Fin (2^(rowBits j E + u + 2*j)) → Fin n → ℂ,
      FlatRIP A (baseK E) (C/(4 : ℝ)^j) := by
  obtain ⟨Ψ,hΨ⟩ := h
  obtain ⟨B,hB⟩ := hΨ.enlarge u
  apply (hB.stack (Fin (2^(2*j)))).to_fin
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, pow_add, pow_add]
    ac_rfl
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, ← pow_add]
    exact hn

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.BaseAt.expand_rows
#print axioms ExplicitRIP.RipSize.BaseAt.expand_cols
