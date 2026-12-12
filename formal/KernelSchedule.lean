import KernelRate

/-! # The kernel and base sparsity exponents at all selected dimensions -/

open Filter Real Topology

namespace ExplicitRIP.RipSize.KernelRate

open Algorithm

/-- The first exponent is for the upper bound on a kernel support,
the second for the certified base sparsity. -/
structure Exponents (J V M : ℕ → ℕ) : Prop where
  obstruction : Tendsto (fun i ↦ log (kernelK (J i) (V i):ℝ) / log (M i:ℝ)) atTop
    (𝓝 (6401/9601))
  sparsity : Tendsto (fun i ↦ log (baseK (V i):ℝ) / log (M i:ℝ)) atTop
    (𝓝 (640077/960100))

theorem exponents {J V M : ℕ → ℕ} (hj : Tendsto J atTop atTop)
    (hv : ∀ᶠ i in atTop, minimum (J i) ≤ V i)
    (hm : ∀ᶠ i in atTop, Band (J i) (V i) 960100 (M i)) : Exponents J V M :=
  ⟨kernel_limit hj hv hm,sparsity_limit hj hv hm⟩

theorem base_exponents (V : ℕ → ℕ) (hv : ∀ᶠ j in atTop, minimum j ≤ V j) :
    Exponents id V (fun j ↦ 2^rowBits j (V j)) :=
  exponents tendsto_id hv (Eventually.of_forall fun j ↦ base j _)

variable {D : ℕ}

theorem main_exponents (hD : 0 < D) :
    Exponents level (exponent D) id ∧ Exponents level (exponent D) (Algorithm.rows D) := by
  have hj : Tendsto level atTop atTop :=
    tendsto_atTop.mpr fun k ↦ (eventually_fit hD k).mono fun _ hi ↦ hi.1
  have hw := eventually_fit hD D
  have hv := hw.mono (fun _ hi ↦ hi.2.2.1)
  have hb := hw.mono fun x hi ↦
    selected hD hi.1 hi.2.1.pos (E:=exponent D x) rfl hi.2.2.2 hi.2.1.fits
  exact ⟨exponents hj hv (hb.mono fun _ hi ↦ hi.1),
    exponents hj hv (hb.mono fun _ hi ↦ hi.2)⟩

theorem slow_exponents (hD : 0 < D) :
    Exponents Slow.level (Slow.exponent D) id ∧
    Exponents Slow.level (Slow.exponent D) (Slow.rows D) := by
  have hj : Tendsto Slow.level atTop atTop :=
    tendsto_atTop.mpr fun k ↦ (Slow.eventually_fit hD k).mono fun _ hi ↦ hi.1
  have hw := Slow.eventually_fit hD D
  have hv := hw.mono (fun _ hi ↦ hi.2.2.1)
  have hb := hw.mono fun x hi ↦
    selected hD hi.1 hi.2.1.pos (E:=Slow.exponent D x) rfl hi.2.2.2 hi.2.1.fits
  exact ⟨exponents hj hv (hb.mono fun _ hi ↦ hi.1),
    exponents hj hv (hb.mono fun _ hi ↦ hi.2)⟩

end ExplicitRIP.RipSize.KernelRate

#print axioms ExplicitRIP.RipSize.KernelRate.base_exponents
#print axioms ExplicitRIP.RipSize.KernelRate.main_exponents
#print axioms ExplicitRIP.RipSize.KernelRate.slow_exponents
