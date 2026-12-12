import KernelAblationTensor
import KernelAblationRate
import RipRestrict

/-! # Removing color variation or sharing a column on one slice defeats base RIP -/

open ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.Kernel

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (D : Data F ι c j E)
  (B₀ : Mtx F (m j E)) (u : Free F (m j E) → ι → EuclideanSpace ℂ ι)

/-- Keep the frame but replace every color matrix by B₀. -/
def fixedColor : RowIndex F ι j E → ColIndex F ι j E → ℂ :=
  D.frame.columns (modulated (fun _ ↦ B₀) D.label u)

/-- Keep both the frame and the color matrices and vary the modulation alone. -/
def remodulated : RowIndex F ι j E → ColIndex F ι j E → ℂ :=
  D.frame.columns (modulated D.colors.matrix D.label u)

theorem fixedColor_kernel (ho : ∀ y, Orthonormal ℂ (u y)) :
    NullAt (D.fixedColor B₀ u) (fixedColorK j E) := by
  have hi : 0 < Fintype.card ι := by rw [D.hι,T]; positivity
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp hi
  have hk := fixed_color D.frame.A (fun _ ↦ B₀) D.label u (D.fixedColor B₀ u)
    (fun _ _ _ _ _ _ ↦ rfl) (dependency _ (kernel_frame_large D.admissible.pos D.hF))
    B₀ (fun _ _ _ _ ↦ rfl) ho r
  rw [kernel_row_card,D.admissible.V_card D.hF,D.hι] at hk
  exact hk

theorem sharedColumn_kernel (X : V F (m j E)) (hs : Shared u X) :
    NullAt (D.remodulated u) (sharedColumnK j E) := by
  have hk := shared_column D.frame.A D.colors.matrix D.label u (D.remodulated u)
    (fun _ _ _ _ _ _ ↦ rfl) (dependency _ (kernel_frame_large D.admissible.pos D.hF)) X hs
  rw [kernel_row_card,D.admissible.V_card D.hF] at hk
  exact hk

theorem fixedColor_no_rip (ho : ∀ y, Orthonormal ℂ (u y)) {δ : ℝ} (hδ : δ < 1) :
    ¬ FlatRIP (D.fixedColor B₀ u) (baseK E) δ :=
  fun h ↦ hδ.not_ge ((D.fixedColor_kernel B₀ u ho).distortion
    (h.mono (KernelRate.ablation_le D.admissible).1 le_rfl))

theorem sharedColumn_no_rip (X : V F (m j E)) (hs : Shared u X) {δ : ℝ} (hδ : δ < 1) :
    ¬ FlatRIP (D.remodulated u) (baseK E) δ :=
  fun h ↦ hδ.not_ge ((D.sharedColumn_kernel u X hs).distortion
    (h.mono (KernelRate.ablation_le D.admissible).2 le_rfl))

theorem actual_no_shared {δ : ℝ} (hr : FlatRIP D.actual (baseK E) δ)
    (hδ : δ < 1) (X : V F (m j E)) : ¬ Shared D.u X :=
  fun hs ↦ D.sharedColumn_no_rip D.u X hs hδ hr

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.fixedColor_kernel
#print axioms ExplicitRIP.RipSize.Data.sharedColumn_kernel
#print axioms ExplicitRIP.RipSize.Data.fixedColor_no_rip
#print axioms ExplicitRIP.RipSize.Data.sharedColumn_no_rip
#print axioms ExplicitRIP.RipSize.Data.actual_no_shared
