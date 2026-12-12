import RipRestrict
import SignListTensor

/-! # Walsh enlargement preserves flatness and the full complex RIP estimate -/

open Finset Real ExplicitRIP.SignList

namespace ExplicitRIP.FlatRIP
noncomputable section

variable {M N H : Type} [Fintype M] [Fintype N] [Fintype H] [DecidableEq H]
  {Ψ : M → N → ℂ} {W : H → H → ℝ} {k : ℕ} {δ : ℝ}

/-- Use the columns of a real orthogonal system as the analysis transform. -/
def walshTensor (W : H → H → ℝ) (Ψ : M → N → ℂ) (r : H × M) (i : H × N) : ℂ :=
  (W i.1 r.1 : ℂ) * Ψ r.2 i.2

private lemma flat_sign (hw : FlatOrthogonal W) (a b : H) :
    W a b = (√(Fintype.card H : ℝ))⁻¹ ∨ W a b = -(√(Fintype.card H : ℝ))⁻¹ := by
  have : Nonempty H := ⟨a⟩
  have hn : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [inv_pow, sq_sqrt hn.le]
  apply mul_left_cancel₀ hn.ne'
  rw [hw.flat, mul_inv_cancel₀ hn.ne']

private lemma walsh_flat_entry (hw : FlatOrthogonal W) (h : FlatRIP Ψ k δ)
    (r : H × M) (i : H × N) :
    walshTensor W Ψ r i = ((√(Fintype.card (H × M) : ℝ) : ℂ))⁻¹ ∨
      walshTensor W Ψ r i = -((√(Fintype.card (H × M) : ℝ) : ℂ))⁻¹ := by
  rw [walshTensor, Fintype.card_prod, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _),
    Complex.ofReal_mul, mul_inv]
  rcases flat_sign hw i.1 r.1 with he | he <;> rcases h.flat r.2 i.2 with ht | ht <;>
    simp [he, ht]

omit [DecidableEq H] [Fintype M] in
lemma tensor_row (W : H → H → ℝ) (Ψ : M → N → ℂ) (x : H × N → ℂ) (a : H) (r : M) :
    ∑ i, walshTensor W Ψ (a,r) i * x i =
    coeff W (fun b ↦ ∑ i, Ψ r i * x (b,i)) a := by
  rw [Fintype.sum_prod_type, coeff]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ ↦ by simp only [walshTensor]; ring

lemma tensor_energy (hw : FlatOrthogonal W) (Ψ : M → N → ℂ) (x : H × N → ℂ) :
    (∑ r, ‖∑ i, walshTensor W Ψ r i * x i‖^2) =
    ∑ b, ∑ r, ‖∑ i, Ψ r i * x (b,i)‖^2 := by
  rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun b r ↦ ‖∑ i, Ψ r i * x (b,i)‖^2)]
  refine sum_congr rfl fun r _ ↦ ?_
  simp_rw [tensor_row]
  exact hw.parseval _

/-- Every slice is supported on the projection of the original support.
Summing the bounds over slices gives the same distortion and sparsity. -/
theorem tensor (h : FlatRIP Ψ k δ) (hw : FlatOrthogonal W) :
    FlatRIP (walshTensor W Ψ) k δ := by
  classical
  refine ⟨walsh_flat_entry hw h, ?_⟩
  intro I hI x hx
  rw [tensor_energy hw, Fintype.sum_prod_type (fun i ↦ ‖x i‖^2), ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  exact h.bounds (I.image Prod.snd) (card_image_le.trans hI) (fun i ↦ x (b,i))
    (fun i hi ↦ hx _ (fun hbi ↦ hi (mem_image_of_mem Prod.snd hbi)))

theorem enlarge (h : FlatRIP Ψ k δ) (b : ℕ) :
    ∃ A : (Fin (2^b) × M) → (Fin (2^b) × N) → ℂ, FlatRIP A k δ := by
  obtain ⟨W,hw⟩ := exists_walsh (X := Fin (2^b)) (Fintype.card_fin _)
  exact ⟨_, h.tensor hw⟩

end
end ExplicitRIP.FlatRIP

#print axioms ExplicitRIP.FlatRIP.tensor
#print axioms ExplicitRIP.FlatRIP.enlarge
