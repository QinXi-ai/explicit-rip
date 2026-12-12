import SignListColumns

/-! # Energy of all groups with different unitary right factors -/

open Finset ExplicitRIP.Assembly ExplicitRIP.SignTest
open scoped ComplexConjugate

namespace ExplicitRIP.SignList.FrameData
noncomputable section

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)
variable {Z : Type} [Fintype Z] (D : K → X → L → Z → Z → ℂ)
variable (f : K → X → L → Z → U × R → ℂ)
variable [Fintype K] [Fintype I] [DecidableEq Z]

/-- The sum of all within-batch terms is bounded on the entire domain,
even without any restriction on the class supports. -/
theorem diagonal_bound {D : K → X → L → Z → Z → ℂ} (hd : ClassData D)
    (f : K → X → L → Z → U × R → ℂ) :
    |(∑ c, ∑ p, ‖∑ i, F.groupOutput D f (F.e.symm (c,i)) p‖^2) -
      ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x)| ≤
      4/3 * gramCut N (L × R) * ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x) := by
  let w (a : K) (s : X) (τ : L) := classMap (D a s τ) (f a s τ)
  have he :
      (∑ a, ∑ s, ∑ τ, ∑ p, ∑ j, ‖w a s τ p j‖^2) = ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x) :=
    sum_congr rfl fun a _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun τ _ ↦ hd.energy a s τ _
  have h := within_batches F.hb F.hS F.hC F.e w
  rw [he] at h
  have hb (c : B) : (∑ p, ‖∑ i, F.groupOutput D f (F.e.symm (c,i)) p‖^2) =
      ∑ p, ∑ z, ‖batchAction F.b F.S F.C c (fun i s τ ↦ w (F.e.symm (c,i)) s τ p) z‖^2 := by
    rw [Fintype.sum_prod_type_right]
    simp only [groupOutput, classOutput, A, Equiv.apply_symm_apply]
    rfl
  simpa only [hb] using h

variable [DecidableEq B]

omit [DecidableEq Z] in
theorem split_energy :
    (∑ p, ‖∑ a, F.groupOutput D f a p‖^2) =
      (∑ c, ∑ p, ‖∑ i, F.groupOutput D f (F.e.symm (c,i)) p‖^2) + (F.crossSum D f).re := by
  rw [batch_split F.e]
  simp_rw [F.groupOutput_pair]
  rfl

theorem energy_bound {D : K → X → L → Z → Z → ℂ} (hd : ClassData D)
    (f : K → X → L → Z → U × R → ℂ) {err : ℝ}
    (hc : ‖F.crossSum D f‖ ≤ err * ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x)) :
    |(∑ p, ‖∑ a, F.groupOutput D f a p‖^2) - ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x)| ≤
      (4/3 * gramCut N (L × R) + err) * ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x) := by
  rw [F.split_energy, add_sub_right_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (F.diagonal_bound hd f)
    ((Complex.abs_re_le_norm _).trans hc))

end
end ExplicitRIP.SignList.FrameData

#print axioms ExplicitRIP.SignList.FrameData.diagonal_bound
#print axioms ExplicitRIP.SignList.FrameData.split_energy
#print axioms ExplicitRIP.SignList.FrameData.energy_bound

