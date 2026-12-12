import ResizeAlgorithmWalsh
import ResizeAlgorithmStack

/-! # Pointwise energy estimates for the stronger classwise statement -/

open Filter Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.RipSize.Blocks
noncomputable section


variable {M N P Q : Type} [Fintype M] [Fintype N] [Fintype P] [Fintype Q]
  {A : M → N → ℂ} {δ δ' : ℝ}

def Bound (A : M → N → ℂ) (δ : ℝ) (x : N → ℂ) : Prop :=
  |(∑ r, ‖∑ i, A r i * x i‖^2) - ∑ i, ‖x i‖^2| ≤ δ * ∑ i, ‖x i‖^2

theorem Bound.mono {x : N → ℂ} (h : Bound A δ x) (he : δ ≤ δ') : Bound A δ' x :=
  le_trans h (mul_le_mul_of_nonneg_right he (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem Bound.reindex {x : Q → ℂ} (e : P ≃ M) (f : Q ≃ N)
    (h : Bound A δ (x ∘ f.symm)) :
    Bound (fun r i ↦ A (e r) (f i)) δ x := by
  have hr (r : M) : ∑ i, A r (f i) * x i = ∑ i, A r i * (x ∘ f.symm) i := by
    rw [← f.sum_comp (fun i ↦ A r i * (x ∘ f.symm) i)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  unfold Bound at *
  simp_rw [hr]
  rw [e.sum_comp (fun r ↦ ‖∑ i, A r i * (x ∘ f.symm) i‖^2)]
  simpa only [Function.comp_apply,f.symm.sum_comp (fun i ↦ ‖x i‖^2)] using h

/-- A zero extension is specified by its values on and off the retained indices. -/
theorem Bound.restrict {x : Q → ℂ} {y : N → ℂ} (f : Q ↪ N)
    (h : Bound A δ y) (hv : ∀ i, y (f i) = x i) (hz : ∀ i, i ∉ Set.range f → y i = 0) :
    Bound (fun r i ↦ A r (f i)) δ x := by
  have hr (r : M) : ∑ i, A r (f i) * x i = ∑ i, A r i * y i :=
    Fintype.sum_of_injective f f.injective _ _ (fun i hi ↦ by rw [hz i hi,mul_zero])
      (fun i ↦ by rw [hv])
  have hx : ∑ i, ‖x i‖^2 = ∑ i, ‖y i‖^2 :=
    Fintype.sum_of_injective f f.injective _ _ (fun i hi ↦ by simp [hz i hi])
      (fun i ↦ by rw [hv])
  unfold Bound
  simp_rw [hr,hx]
  exact h

theorem tensor {H : Type} [Fintype H] [DecidableEq H]
    {W : H → H → ℝ} (hw : SignList.FlatOrthogonal W) (x : H × N → ℂ)
    (h : ∀ b, Bound A δ (fun i ↦ x (b,i))) :
    Bound (FlatRIP.walshTensor W A) δ x := by
  unfold Bound
  rw [FlatRIP.tensor_energy hw, Fintype.sum_prod_type (fun i ↦ ‖x i‖^2),
    ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ h b)

theorem enlarge {a b u : ℕ} {S : Signs (2^a) (2^b)} {x : Fin (2^(b+u)) → ℂ}
    (h : ∀ c, Bound (normalize S) δ (fun i ↦ x ((splitIndex u b).symm (c,i)))) :
    Bound (normalize (enlargeSigns u S)) δ x := by
  have hr := (tensor (SignList.walsh_flat (dyadicBits u)) (x ∘ (splitIndex u b).symm) h).reindex
    (x := x) (splitIndex u a) (splitIndex u b)
  have he : (fun i c ↦ FlatRIP.walshTensor (SignList.walsh (dyadicBits u))
      (normalize S) (splitIndex u a i) (splitIndex u b c)) = normalize (enlargeSigns u S) := by
    funext i c
    simp only [FlatRIP.walshTensor,walshBit_eq,Algorithm.normalize,enlargeSigns,entry_mul]
    rw [mul_comm (2^u),← pow_add]
  rwa [← he]

end
end ExplicitRIP.RipSize.Blocks

#print axioms ExplicitRIP.RipSize.Blocks.Bound.mono
#print axioms ExplicitRIP.RipSize.Blocks.Bound.reindex
#print axioms ExplicitRIP.RipSize.Blocks.Bound.restrict
#print axioms ExplicitRIP.RipSize.Blocks.tensor
#print axioms ExplicitRIP.RipSize.Blocks.enlarge
