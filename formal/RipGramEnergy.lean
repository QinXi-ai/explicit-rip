import RipGram
import RipConsequencesPoint

/-! # Equivalence of the Gram constant and sparse energy bounds

The equivalence holds for any complex matrix. Explicit nonnegativity
handles the cases in which every admissible vector is zero.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace Classical

namespace ExplicitRIP
noncomputable section

variable {M n k : ℕ} {Ψ : Fin M → Fin n → ℂ} {δ : ℝ}

theorem gramDelta_mono (Ψ : Fin M → Fin n → ℂ) {k' : ℕ} (h : k ≤ k') :
    gramDelta Ψ k ≤ gramDelta Ψ k' := by
  obtain ⟨I,hI,he⟩ := gramDelta_attained Ψ k
  exact he.trans_le (gramDefect_le_gramDelta Ψ (hI.trans h))

@[simp] theorem gramDelta_no_columns (Ψ : Fin M → Fin 0 → ℂ) (k : ℕ) :
    gramDelta Ψ k = 0 := by
  obtain ⟨I,_,he⟩ := gramDelta_attained Ψ k
  have hI : I = ∅ := by ext i; exact Fin.elim0 i
  rwa [hI,gramDefect_empty] at he

private theorem energy_restrict (Ψ : Fin M → Fin n → ℂ) (I : Finset (Fin n))
    (x : Fin n → ℂ) (hx : ∀ i ∉ I, x i = 0)
    (v : EuclideanSpace ℂ I) (hv : ∀ i : I, x i = v i) :
    let B := columnSubmatrix Ψ (Function.Embedding.subtype (· ∈ I))
    ‖toEuclideanLin B v‖^2 = ∑ r, ‖∑ i, Ψ r i * x i‖^2 ∧
    ‖v‖^2 = ∑ i, ‖x i‖^2 := by
  have hin : (∑ i : I, ‖v i‖^2) = ∑ i, ‖x i‖^2 := by
    simp_rw [← hv]
    rw [sum_coe_sort I (fun i ↦ ‖x i‖^2)]
    exact sum_subset (subset_univ _) fun i _ hi ↦ by simp [hx i hi]
  have hout (r : Fin M) : (∑ i : I, Ψ r i * v i) = ∑ i, Ψ r i * x i := by
    simp_rw [← hv]
    rw [sum_coe_sort I (fun i ↦ Ψ r i * x i)]
    exact sum_subset (subset_univ _) fun i _ hi ↦ by simp [hx i hi]
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact ⟨sum_congr rfl fun r _ ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) (hout r), hin⟩

theorem energy_of_gram_norm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix (Fin M) ι ℂ) (h : ‖Bᴴ * B - 1‖ ≤ δ) (v : EuclideanSpace ℂ ι) :
    |‖toEuclideanLin B v‖^2 - ‖v‖^2| ≤ δ * ‖v‖^2 := by
  let T := toEuclideanCLM (n := ι) (𝕜 := ℂ) (Bᴴ * B - 1)
  have ht : ‖T‖ ≤ δ := (l2_opNorm_toEuclideanCLM _).trans_le h
  rw [← gram_energy, ContinuousLinearMap.reApplyInnerSelf_apply]
  refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)

theorem sparse_energy_of_gramDelta_le (h : gramDelta Ψ k ≤ δ) : SparseEnergy Ψ k δ := by
  intro x hx
  let I := univ.filter fun i ↦ x i ≠ 0
  have hs : ∀ i ∉ I, x i = 0 := by simp [I]
  let v : EuclideanSpace ℂ I := WithLp.toLp 2 fun i ↦ x i
  obtain ⟨hout,hin⟩ := energy_restrict Ψ I x hs v (fun _ ↦ rfl)
  have hB := (gramDefect_le_gramDelta Ψ (I := I) hx).trans h
  have he := energy_of_gram_norm_le
    (columnSubmatrix Ψ (Function.Embedding.subtype (· ∈ I))) hB v
  rw [hout,hin] at he
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith only [hl,hu]

theorem SparseEnergy.gramDelta_le (h : SparseEnergy Ψ k δ) (hδ : 0 ≤ δ) :
    gramDelta Ψ k ≤ δ := by
  obtain ⟨I,hI,he⟩ := gramDelta_attained Ψ k
  rw [he]
  apply gram_norm_le_of_energy _ hδ
  intro v
  let x (i : Fin n) := if hi : i ∈ I then v ⟨i,hi⟩ else 0
  have hx (i : Fin n) (hi : i ∉ I) : x i = 0 := dite_eq_right hi
  have hs : supportSize x ≤ k := by
    refine (card_le_card ?_).trans hI
    intro i hi
    exact by_contra fun hn ↦ (mem_filter.mp hi).2 (hx i hn)
  obtain ⟨hout,hin⟩ := energy_restrict Ψ I x hx v (fun i ↦ dite_eq_left i.property)
  rw [hout,hin]
  obtain ⟨hl,hu⟩ := h x hs
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

theorem gramDelta_le_iff_sparse_energy :
    gramDelta Ψ k ≤ δ ↔ 0 ≤ δ ∧ SparseEnergy Ψ k δ :=
  ⟨fun h ↦ ⟨(gramDelta_nonneg Ψ k).trans h,sparse_energy_of_gramDelta_le h⟩,
    fun h ↦ h.2.gramDelta_le h.1⟩

theorem gramDelta_isLeast (Ψ : Fin M → Fin n → ℂ) (k : ℕ) :
    IsLeast {δ : ℝ | 0 ≤ δ ∧ SparseEnergy Ψ k δ} (gramDelta Ψ k) :=
  ⟨gramDelta_le_iff_sparse_energy.mp le_rfl, fun _ h ↦ gramDelta_le_iff_sparse_energy.mpr h⟩

end
end ExplicitRIP

#print axioms ExplicitRIP.gramDelta_mono
#print axioms ExplicitRIP.gramDelta_no_columns
#print axioms ExplicitRIP.energy_of_gram_norm_le
#print axioms ExplicitRIP.sparse_energy_of_gramDelta_le
#print axioms ExplicitRIP.SparseEnergy.gramDelta_le
#print axioms ExplicitRIP.gramDelta_le_iff_sparse_energy
#print axioms ExplicitRIP.gramDelta_isLeast
