import KernelTensor
import ExplicitRip

/-! # A structural obstruction for the actual base matrix -/

open Finset ExplicitRIP.Kernel ExplicitRIP.Geometry ExplicitRIP.SignList
open scoped Classical

namespace ExplicitRIP.RipSize

/-- The support size in the two-row construction. -/
def kernelK (j E : ℕ) := (T₀ j+1) * q E^2 * T E / 2

abbrev KernelRows (j : ℕ) := ScalarRow j × SeedRow j × MaskRow j

variable {F ι Y : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {j E : ℕ} {c : ℝ}

lemma kernel_row_card (j : ℕ) : Fintype.card (KernelRows j) = T₀ j := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,T₀]
  ac_rfl

omit [Field F] [DecidableEq F] [Algebra (ZMod 2) F] in
lemma kernel_frame_large (hj : 0 < j) (hF : Fintype.card F = Q j) :
    Fintype.card (KernelRows j) <
      Fintype.card (FrameCol F (FirstSeed j) (SecondSeed j) (FrameIndex j)) := by
  rw [kernel_row_card,Fintype.card_prod,hF,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  have ht : 0 < T₀ j := by rw [T₀_bits]; positivity
  have hf : T₀ j < G j * R j := by
    rw [frame_ratio]
    exact lt_mul_of_one_lt_right ht (one_lt_pow₀ (by decide) (by positivity))
  refine hf.trans_eq ?_
  unfold G R
  ac_rfl

theorem modulated_kernel (a : Admissible j E) (hF : Fintype.card F = Q j)
    (hι : Fintype.card ι = T E)
    (A : F → FirstSeed j → SecondSeed j → KernelRows j → FrameIndex j → ℂ)
    (B : Y → Mtx F (m j E)) (C : F → FirstSeed j → SecondSeed j → V F (m j E) → Y)
    (u : Free F (m j E) → ι → EuclideanSpace ℂ ι)
    (Ψ : RowIndex F ι j E → ColIndex F ι j E → ℂ)
    (he : ∀ p g s τ x i, Ψ p (g,s,τ,x,i) =
      A g s τ p.1 i * modulated B C u g s τ p.2 x)
    (ho : ∀ y, Orthonormal ℂ (u y)) (hf : Cubic.RealFlat (T E : ℝ) u) :
    NullAt Ψ (kernelK j E) := by
  have hT : 1 < Fintype.card ι := by
    rw [hι,T]
    have hp := a.E_pos
    exact one_lt_pow₀ (by decide) (by positivity)
  have hp : 0 < (T E : ℝ) := by unfold T; positivity
  have hk := Kernel.structural A B C u Ψ he (kernel_frame_large a.pos hF) hT ho
    (inv_pos.mpr (Real.sqrt_pos.mpr hp)) hf
  rw [kernel_row_card,a.V_card hF,hι] at hk
  exact hk

namespace Data

variable (D : Data F ι c j E)

/-- A concrete kernel witness exists for every admissible choice,
including all choices of frame, colors and flat modulation. -/
theorem actual_kernel : NullAt D.actual (kernelK j E) :=
  modulated_kernel D.admissible D.hF D.hι D.frame.A D.colors.matrix D.label D.u D.actual
    (fun _ _ _ _ _ _ ↦ rfl) D.localBounds.orthogonal D.flat

theorem actual_kernel_witness :
    ∃ x : ColIndex F ι j E → ℂ, x ≠ 0 ∧
      (univ.filter fun i ↦ x i ≠ 0).card ≤ (T₀ j+1)*q E^2*T E/2 ∧
      ∀ p, ∑ i, D.actual p i * x i = 0 :=
  D.actual_kernel.witness

theorem actual_distortion {δ : ℝ} (h : FlatRIP D.actual (kernelK j E) δ) : 1 ≤ δ :=
  D.actual_kernel.distortion h

theorem actual_no_rip {δ : ℝ} (hδ : δ < 1) : ¬ FlatRIP D.actual (kernelK j E) δ :=
  fun h ↦ hδ.not_ge (D.actual_distortion h)

end Data
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.modulated_kernel
#print axioms ExplicitRIP.RipSize.Data.actual_kernel
#print axioms ExplicitRIP.RipSize.Data.actual_kernel_witness
#print axioms ExplicitRIP.RipSize.Data.actual_no_rip
