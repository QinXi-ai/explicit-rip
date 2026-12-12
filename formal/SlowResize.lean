import SlowResizeLog

/-! # The iterated-logarithm variant of both prescribed dimensions

The sign functions use the same base family, Walsh operation and copying
order as the single-logarithm version. These statements concern dimensions
and restricted isometries. They make no runtime assumption on the supplied
base signs or the selection of field presentations.
-/

open Filter Real

namespace ExplicitRIP.RipSize.Algorithm.Slow

/-- The quantitative conclusion with a common constant for both choices. -/
structure Result (C : ℝ) (M n : ℕ) : Prop where
  positive : 0 < M
  growth : n ≤ M^2
  lower : log (log (M : ℝ))^(1/16 : ℝ) / (2 : ℝ)^32 ≤ (n : ℝ)/M
  upper : (n : ℝ)/M ≤ 2 * log (log (M : ℝ))^(1/16 : ℝ)
  matrix : ∃ Ψ : Fin M → Fin n → ℂ, FlatRIP Ψ (targetK M)
    (8 * (2*C+1) * log (log (M : ℝ))^(-1/224 : ℝ))

variable {D j E M n : ℕ} {C : ℝ}

theorem Shape.result (h : Shape j E M n) (hC : 0 ≤ C)
    (hA : ∃ A : Fin M → Fin n → ℂ, FlatRIP A (baseK E) ((2*C+1)/(4 : ℝ)^j)) :
    Result C M n := by
  refine ⟨by exact_mod_cast h.pos, h.growth, ?_, ?_, ?_⟩
  · have h' : (M : ℝ) * 2^(28*j) ≤ 4*n := by exact_mod_cast h.left
    rw [div_le_div_iff₀ (by positivity) h.pos]
    linarith only [mul_le_mul_of_nonneg_right h.sixteenth_upper h.pos.le, h']
  · have h' : (n : ℝ) ≤ M * (2 : ℝ)^(28*j) := by exact_mod_cast h.right
    rw [div_le_iff₀ h.pos, mul_comm]
    exact h'.trans (mul_le_mul_of_nonneg_left h.sixteenth_lower h.pos.le)
  · obtain ⟨A,hA⟩ := hA
    exact ⟨A, hA.mono h.sparsity (h.decay (by positivity))⟩

private lemma stack_bound (hC : 0 ≤ C) {p : ℕ} (hp : 4^j ≤ p) :
    C / (4 : ℝ)^j + (1 + C/(4 : ℝ)^j)/p ≤ (2*C+1)/(4 : ℝ)^j := by
  have hp' : (4 : ℝ)^j ≤ p := by exact_mod_cast hp
  have he : C / (4 : ℝ)^j ≤ C := div_le_self hC (one_le_pow₀ (by norm_num))
  calc
    _ ≤ C / (4 : ℝ)^j + (1 + C)/(4 : ℝ)^j := by gcongr
    _ = _ := by ring

theorem resizeRows_rip (hf : Fit M j E) (hC : 0 ≤ C) {A : BaseSigns j E}
    (h : FlatRIP (normalize A) (baseK E) (C/(4:ℝ)^j)) :
    FlatRIP (normalize (resizeRows j E M A)) (baseK E) ((2*C+1)/(4:ℝ)^j) := by
  have hm : 2^(rowBits j E + rowTensor j E M) ≤ M :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)).trans (row_shape hf).1
  exact (repeatRows_partial (enlargeSigns_rip _ h) hm).mono le_rfl
    (stack_bound hC (row_copies hf).1)

theorem resizeColumns_rip (hf : Fit n j E) {A : BaseSigns j E}
    (h : FlatRIP (normalize A) (baseK E) (C/(4:ℝ)^j)) :
    FlatRIP (normalize (resizeColumns j E n A)) (baseK E) (C/(4:ℝ)^j) := by
  let u := colTensor j E n
  have he : 2^(2*j) * 2^(rowBits j E + u) = 2^(rowBits j E + u + 2*j) := by
    rw [mul_comm,← pow_add]
  exact prefixColumns_rip (repeatRows_full (enlargeSigns_rip u h) (by positivity) he)
    (col_shape hf).1

private lemma certify {j E M n : ℕ} (hC : 0 ≤ C) (hs : Shape j E M n)
    {S : Signs M n} (h : FlatRIP (normalize S) (baseK E) ((2*C+1)/(4:ℝ)^j)) :
    Result C M n ∧ FlatRIP (normalize S) (targetK M)
      (8*(2*C+1)*Real.log (Real.log (M:ℝ))^(-1/224 : ℝ)) :=
  ⟨hs.result hC ⟨_,h⟩,h.mono hs.sparsity (hs.decay (by positivity))⟩

variable (A : ∀ j E : ℕ, BaseSigns j E) (hD : 0 < D) (hC : 0 ≤ C)
  (h : ∀ᶠ j : ℕ in atTop, ∀ E, minimum j ≤ E → increment D j ∣ E →
    FlatRIP (normalize (A j E)) (baseK E) (C/(4:ℝ)^j))

include hD hC h

theorem byRows_result :
    ∀ᶠ M : ℕ in atTop, Result C M (columns D M) ∧
      FlatRIP (normalize (byRows D M (A (level M) (exponent D M)))) (targetK M)
        (8*(2*C+1)*Real.log (Real.log (M:ℝ))^(-1/224 : ℝ)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_fit hD a] with M hM
  obtain ⟨hj,hf,hE,hd⟩ := hM
  exact certify hC (row_shape hf).2 (resizeRows_rip hf hC (ha _ hj _ hE hd))

theorem byColumns_result :
    ∀ᶠ n : ℕ in atTop, IsSquare (rows D n) ∧ Result C (rows D n) n ∧
      FlatRIP (normalize (byColumns D n (A (level n) (exponent D n)))) (targetK (rows D n))
        (8*(2*C+1)*Real.log (Real.log (rows D n:ℝ))^(-1/224 : ℝ)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_fit hD a] with n hn
  obtain ⟨hj,hf,hE,hd⟩ := hn
  obtain ⟨_,hq,hs⟩ := col_shape hf
  refine ⟨hq,certify hC hs ((resizeColumns_rip hf (ha _ hj _ hE hd)).mono le_rfl ?_)⟩
  exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)

theorem resize_result :
    (∀ᶠ M : ℕ in atTop, Result C M (columns D M) ∧
      FlatRIP (normalize (byRows D M (A (level M) (exponent D M)))) (targetK M)
        (8*(2*C+1)*Real.log (Real.log (M:ℝ))^(-1/224 : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop, IsSquare (rows D n) ∧ Result C (rows D n) n ∧
      FlatRIP (normalize (byColumns D n (A (level n) (exponent D n)))) (targetK (rows D n))
        (8*(2*C+1)*Real.log (Real.log (rows D n:ℝ))^(-1/224 : ℝ))) :=
  ⟨byRows_result A hD hC h,byColumns_result A hD hC h⟩

end ExplicitRIP.RipSize.Algorithm.Slow

#print axioms ExplicitRIP.RipSize.Algorithm.Slow.byRows_result
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.byColumns_result
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.resize_result
