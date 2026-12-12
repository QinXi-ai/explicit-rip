import RipRestrict
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian

/-! # The restricted isometry constant as a finite maximum of Gram norms

All matrix norms in this file are Euclidean operator norms. The empty
support is included so that the maximum exists even for sparsity zero.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace ExplicitRIP
noncomputable section

variable {M n k : ℕ} {Ψ : Fin M → Fin n → ℂ} {δ : ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Columns in the order specified by an arbitrary embedding. -/
def columnSubmatrix (Ψ : Fin M → Fin n → ℂ) (e : ι ↪ Fin n) : Matrix (Fin M) ι ℂ :=
  Matrix.of fun r i ↦ Ψ r (e i)

theorem gram_energy (B : Matrix (Fin M) ι ℂ) (x : EuclideanSpace ℂ ι) :
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) (Bᴴ * B - 1)).reApplyInnerSelf x =
      ‖toEuclideanLin B x‖^2 - ‖x‖^2 := by
  have hmul : toEuclideanLin (Bᴴ * B) = (toEuclideanLin Bᴴ).comp (toEuclideanLin B) :=
    toLpLin_mul 2 2 2 _ _
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, map_sub, map_one,
    _root_.sub_apply, one_apply_eq_self,
    inner_sub_left, map_sub, inner_self_eq_norm_sq]
  change RCLike.re (inner ℂ (toEuclideanLin (Bᴴ * B) x) x) - _ = _
  rw [hmul, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]

/-- The Rayleigh quotient of the centered Gram operator recovers
the exact energy distortion, including its sign. -/
theorem gram_norm_le_of_energy (B : Matrix (Fin M) ι ℂ) (hδ : 0 ≤ δ)
    (h : ∀ x : EuclideanSpace ℂ ι, |‖toEuclideanLin B x‖^2 - ‖x‖^2| ≤ δ * ‖x‖^2) :
    ‖Bᴴ * B - 1‖ ≤ δ := by
  have hs : (toEuclideanLin (Bᴴ * B - 1)).IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr
      ((isHermitian_conjTranspose_mul_self B).sub isHermitian_one)
  rw [← l2_opNorm_toEuclideanCLM, ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ (by
    rw [coe_toEuclideanCLM_eq_toEuclideanLin]
    exact hs)]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simpa [hx] using hδ
  rw [ContinuousLinearMap.rayleighQuotient, gram_energy, abs_div, abs_sq,
    div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  exact h x

/-- Any ordered family of at most k distinct columns satisfies the same bound. -/
theorem FlatRIP.gram_norm_le (h : FlatRIP Ψ k δ) (hδ : 0 ≤ δ)
    (e : ι ↪ Fin n) (he : Fintype.card ι ≤ k) :
    let B := columnSubmatrix Ψ e
    ‖Bᴴ * B - 1‖ ≤ δ := by
  apply gram_norm_le_of_energy _ hδ
  intro x
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact (h.restrict e).bounds univ (by rwa [card_univ]) x.ofLp (by simp)

/-- The operator norm of the centered Gram matrix on a given support. -/
def gramDefect (Ψ : Fin M → Fin n → ℂ) (I : Finset (Fin n)) : ℝ :=
  let B := columnSubmatrix Ψ (Function.Embedding.subtype (· ∈ I))
  ‖Bᴴ * B - 1‖

theorem gramDefect_nonneg (Ψ : Fin M → Fin n → ℂ) (I : Finset (Fin n)) :
    0 ≤ gramDefect Ψ I := norm_nonneg _

@[simp] theorem gramDefect_empty (Ψ : Fin M → Fin n → ℂ) :
    gramDefect Ψ ∅ = 0 := by
  unfold gramDefect
  dsimp only
  apply norm_eq_zero.mpr
  ext i
  exact False.elim (notMem_empty _ i.property)

def gramSupports (n k : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun I ↦ I.card ≤ k

@[simp] theorem mem_gramSupports (I : Finset (Fin n)) : I ∈ gramSupports n k ↔ I.card ≤ k :=
  by simp [gramSupports]

theorem gramSupports_nonempty (n k : ℕ) : (gramSupports n k).Nonempty :=
  ⟨∅, by simp⟩

/-- The standard restricted isometry constant for the complex matrix Ψ. -/
def gramDelta (Ψ : Fin M → Fin n → ℂ) (k : ℕ) : ℝ :=
  (gramSupports n k).sup' (gramSupports_nonempty n k) (gramDefect Ψ)

theorem gramDefect_le_gramDelta (Ψ : Fin M → Fin n → ℂ) {I : Finset (Fin n)}
    (hI : I.card ≤ k) : gramDefect Ψ I ≤ gramDelta Ψ k :=
  le_sup' (gramDefect Ψ) ((mem_gramSupports I).mpr hI)

theorem gramDelta_attained (Ψ : Fin M → Fin n → ℂ) (k : ℕ) :
    ∃ I : Finset (Fin n), I.card ≤ k ∧ gramDelta Ψ k = gramDefect Ψ I := by
  obtain ⟨I,hI,he⟩ := exists_mem_eq_sup' (gramSupports_nonempty n k) (gramDefect Ψ)
  exact ⟨I,(mem_gramSupports I).mp hI,he⟩

theorem gramDelta_nonneg (Ψ : Fin M → Fin n → ℂ) (k : ℕ) : 0 ≤ gramDelta Ψ k :=
  (gramDefect_nonneg Ψ ∅).trans (gramDefect_le_gramDelta Ψ (by simp))

@[simp] theorem gramDelta_zero (Ψ : Fin M → Fin n → ℂ) : gramDelta Ψ 0 = 0 := by
  obtain ⟨I,hI,he⟩ := gramDelta_attained Ψ 0
  rwa [card_eq_zero.mp (Nat.eq_zero_of_le_zero hI), gramDefect_empty] at he

theorem FlatRIP.gramDelta_le (h : FlatRIP Ψ k δ) (hδ : 0 ≤ δ) : gramDelta Ψ k ≤ δ := by
  obtain ⟨I,hI,he⟩ := gramDelta_attained Ψ k
  rw [he]
  exact h.gram_norm_le hδ (Function.Embedding.subtype (· ∈ I)) (by rwa [Fintype.card_coe])

end
end ExplicitRIP

#print axioms ExplicitRIP.gram_energy
#print axioms ExplicitRIP.gram_norm_le_of_energy
#print axioms ExplicitRIP.FlatRIP.gram_norm_le
#print axioms ExplicitRIP.gramDefect_empty
#print axioms ExplicitRIP.gramDelta_attained
#print axioms ExplicitRIP.gramDelta_nonneg
#print axioms ExplicitRIP.gramDelta_zero
#print axioms ExplicitRIP.FlatRIP.gramDelta_le
