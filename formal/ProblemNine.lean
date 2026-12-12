import GramLimits
import KernelSchedule

/-!
# The asymptotic requirements in Kümmerle and Mixon, Problem 9

The matrices in the conclusion are evaluated by a fixed Boolean function
of the dimension and indices. The polynomial bit algorithm for these
functions is given in Appendix F of the paper. No running-time assumption
is used in any statement about their values or the restricted norms.
-/

open Filter Real Topology

namespace ExplicitRIP.RipSize.Algorithm

-- The natural-power comparisons use these two fixed six-digit exponents.
set_option exponentiation.threshold 960100

/-- The full base order has the stated limiting exponent from below.
Writing the upper inequality with natural powers avoids logarithms
of zero at small dimensions. -/
theorem order_upper :
    ∀ᶠ x : ℕ in atTop,
      order x ^ 960100 ≤ x ^ 640077 ∧
      order x ^ 960100 ≤ rows multiplier x ^ 640077 ∧
      Slow.order x ^ 960100 ≤ x ^ 640077 ∧
      Slow.order x ^ 960100 ≤ Slow.rows multiplier x ^ 640077 := by
  have aux {j E m : ℕ} (h : KernelRate.Band j E 960100 m) :
      baseK E ^ 960100 ≤ m ^ 640077 := by
    refine le_trans ?_ (Nat.pow_le_pow_left h.lower 640077)
    rw [baseK,← pow_mul,← pow_mul]
    exact le_of_eq (congrArg (fun k : ℕ ↦ (2:ℕ)^k) (by ring))
  have hD : 0 < multiplier := Slope.samplerM₂_pos _
  filter_upwards [eventually_fit hD multiplier, Slow.eventually_fit hD multiplier] with x h g
  obtain ⟨hr,hc⟩ := KernelRate.selected hD h.1 h.2.1.pos (E:=exponent multiplier x) rfl
    h.2.2.2 h.2.1.fits
  obtain ⟨sr,sc⟩ := KernelRate.selected hD g.1 g.2.1.pos (E:=Slow.exponent multiplier x) rfl
    g.2.2.2 g.2.1.fits
  exact ⟨aux hr,aux hc,aux sr,aux sc⟩

/-- All four limits concern the same family. The distortion is the
maximum over *all* column sets of size at most k of the operator
norm of their centered Gram matrix, including the empty set. -/
structure Asymptotics (M n k : ℕ → ℕ) (A : ∀ x, Signs (M x) (n x)) : Prop where
  diverges : Tendsto M atTop atTop
  ratio : Tendsto (fun x ↦ (M x:ℝ) / n x) atTop (𝓝 0)
  rip : Tendsto (fun x ↦ gramDelta (normalize (A x)) (k x)) atTop (𝓝 0)
  exponent : Tendsto (fun x ↦ log (k x:ℝ) / log (M x:ℝ)) atTop (𝓝 (640077/960100))
  below : ∀ᶠ x : ℕ in atTop, k x ^ 960100 ≤ M x ^ 640077
  above : ∀ᶠ x : ℕ in atTop, ⌈(M x:ℝ)^(2/3+1/100000:ℝ)⌉₊ ≤ k x

theorem problem_nine :
    (2/3:ℝ) < 640077/960100 ∧
    Asymptotics id (columns multiplier) order fromRows ∧
    Asymptotics (rows multiplier) id order fromColumns ∧
    Asymptotics id (Slow.columns multiplier) Slow.order Slow.fromRows ∧
    Asymptotics (Slow.rows multiplier) id Slow.order Slow.fromColumns := by
  obtain ⟨C,_,⟨pr,pc,_,_⟩,⟨sr,sc,_,_⟩⟩ := explicit_families
  obtain ⟨hr,hc,ur,uc⟩ := orders_vanish
  have hD : 0 < multiplier := Slope.samplerM₂_pos _
  obtain ⟨mr,mc⟩ := KernelRate.main_exponents hD
  obtain ⟨lr,lc⟩ := KernelRate.slow_exponents hD
  exact ⟨by norm_num,
    ⟨pr.rows,pr.ratio,hr,mr.sparsity,order_upper.mono fun _ h ↦ h.1,
      order_ge_target.mono fun _ h ↦ h.1⟩,
    ⟨pc.rows,pc.ratio,hc,mc.sparsity,order_upper.mono fun _ h ↦ h.2.1,
      order_ge_target.mono fun _ h ↦ h.2.1⟩,
    ⟨sr.rows,sr.ratio,ur,lr.sparsity,order_upper.mono fun _ h ↦ h.2.2.1,
      order_ge_target.mono fun _ h ↦ h.2.2.1⟩,
    ⟨sc.rows,sc.ratio,uc,lc.sparsity,order_upper.mono fun _ h ↦ h.2.2.2,
      order_ge_target.mono fun _ h ↦ h.2.2.2⟩⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.order_upper
#print axioms ExplicitRIP.RipSize.Algorithm.problem_nine
