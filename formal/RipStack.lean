import RipRestrict

/-! # Full copies and a partial last copy, with a common normalization -/

open Finset Real

namespace ExplicitRIP.FlatRIP
noncomputable section

/-- A partial copy has energy between zero and that of a full copy.
After renormalization it changes the energy by at most Y/p. -/
lemma partial_error {m p r X Y Z δ : ℝ} (hm : 0 < m) (hp : 0 < p)
    (hr : 0 ≤ r) (hr' : r ≤ m) (hz : 0 ≤ Z) (hz' : Z ≤ Y)
    (h : |Y-X| ≤ δ*X) :
    |m/(p*m+r) * (p*Y+Z) - X| ≤ (δ + (1+δ)/p) * X := by
  have hy := hz.trans hz'
  have hd : 0 < p*m+r := by positivity
  have hn : |m*Z - r*Y| ≤ m*Y := by
    rw [abs_le]
    constructor
    · linarith only [mul_nonneg hm.le hz, mul_le_mul_of_nonneg_right hr' hy]
    · linarith only [mul_le_mul_of_nonneg_left hz' hm.le, mul_nonneg hr hy]
  have hgap : |m/(p*m+r) * (p*Y+Z) - Y| ≤ Y/p := by
    rw [show m/(p*m+r) * (p*Y+Z) - Y = (m*Z - r*Y)/(p*m+r) by field_simp; ring,
      abs_div, abs_of_pos hd, div_le_div_iff₀ hd hp]
    linarith only [mul_le_mul_of_nonneg_right hn hp.le, mul_nonneg hr hy]
  have hupper : Y ≤ (1+δ)*X := by linarith only [(abs_le.mp h).2]
  refine (abs_sub_le _ Y _).trans ((add_le_add hgap h).trans ?_)
  have hu := div_le_div_of_nonneg_right hupper hp.le
  rw [add_mul, div_mul_eq_mul_div]
  linarith only [hu]

variable {M N P R T : Type} [Fintype M] [Fintype N] [Fintype P] [Fintype R] [Fintype T]
  {Ψ : M → N → ℂ} {k : ℕ} {δ : ℝ}

/-- Copy the indicated rows and adjust every entry to the new row count. -/
def copyRows (f : T → M) (Ψ : M → N → ℂ) (r : T) (i : N) : ℂ :=
  ((√(Fintype.card M : ℝ) / √(Fintype.card T : ℝ) : ℝ) : ℂ) * Ψ (f r) i

lemma copy_energy (f : T → M) (Ψ : M → N → ℂ) (x : N → ℂ) :
    (∑ r, ‖∑ i, copyRows f Ψ r i * x i‖^2) =
    (Fintype.card M : ℝ) / Fintype.card T * ∑ r, ‖∑ i, Ψ (f r) i * x i‖^2 := by
  simp only [copyRows, mul_assoc, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, div_pow, sq_sqrt (Nat.cast_nonneg _)]

variable [Nonempty M]

private lemma copy_flat (h : FlatRIP Ψ k δ) (f : T → M) (r : T) (i : N) :
    copyRows f Ψ r i = ((√(Fintype.card T : ℝ) : ℂ))⁻¹ ∨
    copyRows f Ψ r i = -((√(Fintype.card T : ℝ) : ℂ))⁻¹ := by
  have hm : (√(Fintype.card M : ℝ) : ℂ) ≠ 0 := by positivity
  have he : ((√(Fintype.card M : ℝ) / √(Fintype.card T : ℝ) : ℝ) : ℂ) *
      ((√(Fintype.card M : ℝ) : ℂ))⁻¹ = ((√(Fintype.card T : ℝ) : ℂ))⁻¹ := by
    rw [Complex.ofReal_div, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hm, one_mul]
  rcases h.flat (f r) i with ht | ht
  · left; rwa [copyRows, ht]
  · right; rw [copyRows, ht, mul_neg, he]

variable [Nonempty P]

/-- Full copies preserve the distortion without any loss. -/
theorem stack (h : FlatRIP Ψ k δ) (P : Type) [Fintype P] [Nonempty P] :
    FlatRIP (copyRows (Prod.snd : P × M → M) Ψ) k δ := by
  refine ⟨copy_flat h _, ?_⟩
  intro I hI x hx
  rw [copy_energy, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hm : 0 < (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp : 0 < (Fintype.card P : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [← mul_assoc, show (Fintype.card M : ℝ) / (Fintype.card P * (Fintype.card M : ℝ)) *
      Fintype.card P = 1 by field_simp, one_mul]
  exact h.bounds I hI x hx

/-- Each row in the final partial copy is taken at most once. -/
theorem stack_partial (h : FlatRIP Ψ k δ) (P : Type) [Fintype P] [Nonempty P] (e : R ↪ M) :
    FlatRIP (copyRows (Sum.elim (Prod.snd : P × M → M) e) Ψ) k
      (δ + (1+δ)/(Fintype.card P : ℝ)) := by
  refine ⟨copy_flat h _, ?_⟩
  intro I hI x hx
  rw [copy_energy, Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul]
  let w (r : M) := ‖∑ i, Ψ r i * x i‖^2
  have hw (r : M) : 0 ≤ w r := sq_nonneg _
  have he : ∑ r, w (e r) ≤ ∑ r, w r := by
    rw [← sum_map univ e w]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun r _ _ ↦ hw r)
  exact partial_error (by positivity) (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Fintype.card_le_of_injective e e.injective))
    (sum_nonneg (fun _ _ ↦ hw _)) he (h.bounds I hI x hx)

end
end ExplicitRIP.FlatRIP

#print axioms ExplicitRIP.FlatRIP.stack
#print axioms ExplicitRIP.FlatRIP.stack_partial
