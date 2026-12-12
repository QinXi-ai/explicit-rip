import KernelEntry
import KernelSchedule
import RipRestrict

/-! # A structural upper bound on RIP sparsity for the generated matrices -/

open Filter ExplicitRIP.Kernel

namespace ExplicitRIP.RipSize.Algorithm

/-- The obstruction is an upper bound for the minimum support of a nonzero
kernel vector. The two limits compare this bound with the base sparsity. -/
structure Obstruction (J V M N : ℕ → ℕ) (A : ∀ x, Signs (M x) (N x)) : Prop where
  exponents : KernelRate.Exponents J V M
  witness : ∀ᶠ x : ℕ in atTop, NullAt (normalize (A x)) (kernelK (J x) (V x))

theorem Obstruction.distortion {J V M N : ℕ → ℕ} {A : ∀ x, Signs (M x) (N x)}
    (h : Obstruction J V M N A) :
    ∀ᶠ x : ℕ in atTop, ∀ k ≥ kernelK (J x) (V x), ∀ δ : ℝ,
      FlatRIP (normalize (A x)) k δ → 1 ≤ δ :=
  h.witness.mono fun _ hw _ hk _ hr ↦ hw.distortion (hr.mono hk le_rfl)

theorem base_obstruction (V : ℕ → ℕ) (ha : ∀ᶠ j : ℕ in atTop, Admissible j (V j)) :
    Obstruction id V (fun j ↦ 2^rowBits j (V j)) (fun j ↦ 2^colBits j (V j))
      (fun j ↦ base j (V j)) :=
  ⟨KernelRate.base_exponents V (ha.mono fun _ hi ↦ hi.size),ha.mono fun _ hi ↦ base_kernel hi⟩

theorem main_obstruction :
    Obstruction level (exponent multiplier) id (columns multiplier) fromRows ∧
    Obstruction level (exponent multiplier) (rows multiplier) id fromColumns := by
  obtain ⟨hr,hc⟩ := KernelRate.main_exponents (D:=multiplier) (Slope.samplerM₂_pos _)
  exact ⟨⟨hr,selected_kernels.mono fun _ hi ↦ hi.1⟩,
    ⟨hc,selected_kernels.mono fun _ hi ↦ hi.2⟩⟩

theorem slow_obstruction :
    Obstruction Slow.level (Slow.exponent multiplier) id (Slow.columns multiplier)
      (fun x ↦ Slow.byRows multiplier x (base (Slow.level x) (Slow.exponent multiplier x))) ∧
    Obstruction Slow.level (Slow.exponent multiplier) (Slow.rows multiplier) id
      (fun x ↦ Slow.byColumns multiplier x (base (Slow.level x) (Slow.exponent multiplier x))) := by
  obtain ⟨hr,hc⟩ := KernelRate.slow_exponents (D:=multiplier) (Slope.samplerM₂_pos _)
  exact ⟨⟨hr,slow_selected_kernels.mono fun _ hi ↦ hi.1⟩,
    ⟨hc,slow_selected_kernels.mono fun _ hi ↦ hi.2⟩⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Obstruction.distortion
#print axioms ExplicitRIP.RipSize.Algorithm.base_obstruction
#print axioms ExplicitRIP.RipSize.Algorithm.main_obstruction
#print axioms ExplicitRIP.RipSize.Algorithm.slow_obstruction
