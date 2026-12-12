import KernelActual
import KernelTransport
import EntryAlgorithmRates
import SlowResize

/-! # Dependencies for the executable Boolean matrices -/

open Filter ExplicitRIP.Kernel

namespace ExplicitRIP.RipSize.Algorithm

variable {j E : ℕ}

/-- For the generated tensor only flatness and orthogonality of the
modulation are needed, independently of any local norm estimates. -/
theorem tensor_kernel [NeZero j] [NeZero E] (a : Admissible j E) :
    NullAt (tensor a) (kernelK j E) := by
  have ho : ∀ y, Orthonormal ℂ (Binary.modColumns (mod_size a) y) :=
    Walsh.signColumns_orthonormal (Binary.modulation (mod_size a)) _
      (Walsh.seedSigns_sq _ _) (Binary.columns_orthonormal _)
  have hf := Binary.modColumns_flat (mod_size a)
  rw [Binary.card] at hf
  exact modulated_kernel a (scalar_card j) (label_card E) (actualFrame j a.level).A
    (fun z : FirstColor j E × SecondColor j E ↦
      firstPencil j E z.1 + secondPencil j E z.2)
    (colorPair a) (Binary.modColumns (mod_size a)) (tensor a)
    (fun _ _ _ _ _ _ ↦ rfl) ho hf

theorem base_kernel (a : Admissible j E) :
    NullAt (normalize (base j E)) (kernelK j E) := by
  let : NeZero j := ⟨a.pos.ne'⟩
  let : NeZero E := ⟨a.E_pos.ne'⟩
  refine (tensor_kernel a).copy _ (colIndex a).toEmbedding (rowIndex a).symm (fun _ ↦ 1) ?_
  intro p i
  rw [one_mul,tensor_entry,Equiv.apply_symm_apply]
  rfl

theorem resized_kernels (a : Admissible j E) (x : ℕ) (hn : 2^colBits j E ≤ x) :
    NullAt (normalize (resizeRows j E x (base j E))) (kernelK j E) ∧
    NullAt (normalize (resizeColumns j E x (base j E))) (kernelK j E) :=
  ⟨enlarged_kernel (base_kernel a) _ _,truncated_kernel (base_kernel a) _ _ hn⟩

theorem selected_kernels :
    ∀ᶠ x : ℕ in atTop,
      NullAt (normalize (fromRows x)) (kernelK (level x) (exponent multiplier x)) ∧
      NullAt (normalize (fromColumns x)) (kernelK (level x) (exponent multiplier x)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp eventually_admissible
  have hD : 0 < multiplier := Slope.samplerM₂_pos _
  filter_upwards [eventually_fit hD k] with x hx
  obtain ⟨hj,hf,hE,hd⟩ := hx
  exact resized_kernels (hk _ hj _ hE hd) x (Nat.pow_le_of_le_log hf.pos.ne' hf.fits)

theorem slow_selected_kernels :
    ∀ᶠ x : ℕ in atTop,
      let j := Slow.level x
      let E := Slow.exponent multiplier x
      NullAt (normalize (Slow.byRows multiplier x (base j E))) (kernelK j E) ∧
      NullAt (normalize (Slow.byColumns multiplier x (base j E))) (kernelK j E) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp eventually_admissible
  have hD : 0 < multiplier := Slope.samplerM₂_pos _
  filter_upwards [Slow.eventually_fit hD k] with x hx
  obtain ⟨hj,hf,hE,hd⟩ := hx
  exact resized_kernels (hk _ hj _ hE hd) x (Nat.pow_le_of_le_log hf.pos.ne' hf.fits)

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.tensor_kernel
#print axioms ExplicitRIP.RipSize.Algorithm.base_kernel
#print axioms ExplicitRIP.RipSize.Algorithm.selected_kernels
#print axioms ExplicitRIP.RipSize.Algorithm.slow_selected_kernels
