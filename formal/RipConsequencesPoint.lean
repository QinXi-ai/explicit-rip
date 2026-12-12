import RipSizes

/-! # Normalization and sparse complex-vector estimates for a specified matrix -/

open Finset
open scoped Classical

namespace ExplicitRIP

noncomputable section

/-- Count the nonzero coefficients directly, without a supplied support set. -/
def supportSize {n : ℕ} (x : Fin n → ℂ) := (univ.filter fun i ↦ x i ≠ 0).card

/-- Two-sided energy inequalities with the full complex coefficient vector. -/
def SparseEnergy {M n : ℕ} (Ψ : Fin M → Fin n → ℂ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Fin n → ℂ, supportSize x ≤ k →
    (1-δ) * (∑ i, ‖x i‖^2) ≤ ∑ r, ‖∑ i, Ψ r i * x i‖^2 ∧
    (∑ r, ‖∑ i, Ψ r i * x i‖^2) ≤ (1+δ) * (∑ i, ‖x i‖^2)

variable {M n k : ℕ} {Ψ : Fin M → Fin n → ℂ} {δ : ℝ}

/-- The sign normalization forces exact unit column norms at every positive
row count, independently of the distortion and sparsity estimates. -/
theorem FlatRIP.unit_columns (h : FlatRIP Ψ k δ) (hM : 0 < M) (i : Fin n) :
    (∑ r, ‖Ψ r i‖^2) = 1 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have he (r : Fin M) : ‖Ψ r i‖^2 = (M : ℝ)⁻¹ := by
    have hf := h.flat r i
    rw [Fintype.card_fin] at hf
    rcases hf with h₁|h₁ <;>
      simp only [h₁,norm_neg,norm_inv,Complex.norm_of_nonneg (Real.sqrt_nonneg _),inv_pow,
        Real.sq_sqrt hm.le]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hm.ne']

theorem FlatRIP.sparse_energy (h : FlatRIP Ψ k δ) : SparseEnergy Ψ k δ := by
  intro x hx
  have he := h.bounds (univ.filter fun i ↦ x i ≠ 0) hx x (by
    intro i hi
    by_contra hne
    exact hi (mem_filter.mpr ⟨mem_univ _,hne⟩))
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith only [hl,hu]

namespace RipSize

def distortion (C : ℝ) (M : ℕ) := 8 * (2*C+1) * Real.log (M : ℝ)^(-1/224 : ℝ)

/-- The prescribed dimensions and the estimate for the given matrix. -/
def Proven (C : ℝ) (M n : ℕ) (Ψ : Fin M → Fin n → ℂ) : Prop :=
  Result C M n ∧ FlatRIP Ψ (targetK M) (distortion C M)

/-- Conclusions for the very same matrix, including an absolute constant
distortion bound and the sharper bound depending on M. -/
structure Certified (C : ℝ) (M n : ℕ) (Ψ : Fin M → Fin n → ℂ) : Prop where
  proven : Proven C M n Ψ
  small : distortion C M ≤ 1/2
  columns : ∀ i, (∑ r, ‖Ψ r i‖^2) = 1
  energy : SparseEnergy Ψ (targetK M) (distortion C M)
  half : FlatRIP Ψ (targetK M) (1/2)
  energy_half : SparseEnergy Ψ (targetK M) (1/2)

variable {C : ℝ}

theorem Result.proven (h : Result C M n) : ∃ Ψ, Proven C M n Ψ := by
  obtain ⟨Ψ,hΨ⟩ := h.matrix
  exact ⟨Ψ,h,hΨ⟩

theorem Proven.certify (h : Proven C M n Ψ) (hs : distortion C M ≤ 1/2) :
    Certified C M n Ψ :=
  ⟨h,hs,h.2.unit_columns h.1.positive,h.2.sparse_energy,h.2.mono le_rfl hs,
    (h.2.mono le_rfl hs).sparse_energy⟩

end RipSize
end
end ExplicitRIP

#print axioms ExplicitRIP.FlatRIP.unit_columns
#print axioms ExplicitRIP.FlatRIP.sparse_energy
#print axioms ExplicitRIP.RipSize.Result.proven
#print axioms ExplicitRIP.RipSize.Proven.certify
