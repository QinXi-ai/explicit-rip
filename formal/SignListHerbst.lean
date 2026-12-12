import SignListRel

/-! # Integrating the logarithmic moment inequality from zero -/

open Filter Topology

namespace ExplicitRIP.SignList

/-- Herbst's argument. Subtracting the linear correction makes the
quotient decreasing on the positive half-line. Its right limit at
zero is the derivative at zero. -/
theorem herbst {f p : ℝ → ℝ} {C : ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (p x) x)
    (h : ∀ x, 0 < x → x * p x - f x ≤ C * x^2) {t : ℝ} (ht : 0 < t) :
    f t ≤ t * p 0 + C * t^2 := by
  let g (x : ℝ) := f x / x - C * x
  have hg (x : ℝ) (hx : 0 < x) :
      HasDerivAt g ((p x * x - f x) / x^2 - C) x := by
    have hder := ((hd x).div (hasDerivAt_id' x) hx.ne').sub
      ((hasDerivAt_id' x).const_mul C)
    simpa only [mul_one] using! hder
  have hm : AntitoneOn g (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp : 0 < x := interior_subset hx
      rw [(hg x hp).deriv, sub_nonpos, div_le_iff₀ (pow_pos hp _), mul_comm (p x)]
      exact h x hp
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (p 0)) := by
    have hs := (hd 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [g, h0, zero_add, sub_zero, smul_eq_mul, ← div_eq_inv_mul, mul_zero] using
      hs.sub (hid.const_mul C)
  have hb : g t ≤ p 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht hxt.le
  have hh := (div_le_iff₀ ht).mp (sub_le_iff_le_add.mp hb)
  linarith only [hh]

end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.herbst

