import SlowResize
import RipConsequencesLimits

/-! # Limits and fixed-distortion guarantees for the iterated-logarithm family -/

open Filter Real Topology

namespace ExplicitRIP.RipSize.Algorithm.Slow

noncomputable def distortion (C : ℝ) (M : ℕ) :=
  8 * (2*C+1) * log (log (M : ℝ))^(-1/224 : ℝ)

/-- The prescribed dimensions and the estimate for the given matrix. -/
def Proven (C : ℝ) (M n : ℕ) (Ψ : Fin M → Fin n → ℂ) : Prop :=
  Result C M n ∧ FlatRIP Ψ (targetK M) (distortion C M)

/-- Conclusions for the very same matrix, including an absolute constant
distortion bound and the sharper bound depending on M. -/
structure Certified (C : ℝ) (M n : ℕ) (Ψ : Fin M → Fin n → ℂ) : Prop where
  proven : Proven C M n Ψ
  small : distortion C M ≤ 1/2
  columns : ∀ i, (∑ r, ‖Ψ r i‖^2) = 1
  energy : SparseEnergy Ψ (targetK M) (distortion C M)
  half : FlatRIP Ψ (targetK M) (1/2)
  energy_half : SparseEnergy Ψ (targetK M) (1/2)

theorem Proven.certify {C : ℝ} {M n : ℕ} {Ψ : Fin M → Fin n → ℂ}
    (h : Proven C M n Ψ) (hs : distortion C M ≤ 1/2) : Certified C M n Ψ :=
  ⟨h,hs,h.2.unit_columns h.1.positive,h.2.sparse_energy,h.2.mono le_rfl hs,
    (h.2.mono le_rfl hs).sparse_energy⟩

variable {α : Type*} {l : Filter α} {C : ℝ} {M n : α → ℕ}

theorem loglog_rows (hM : Tendsto M l atTop) :
    Tendsto (fun i ↦ log (log (M i:ℝ))) l atTop :=
  tendsto_log_atTop.comp (log_rows hM)

theorem distortion_zero (C : ℝ) (hM : Tendsto M l atTop) :
    Tendsto (fun i ↦ distortion C (M i)) l (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1/224 by norm_num)).comp (loglog_rows hM)
  simpa only [distortion,Function.comp_apply,neg_div,mul_zero] using h.const_mul (8*(2*C+1))

theorem compression_diverges (hM : Tendsto M l atTop)
    (h : ∀ᶠ i in l, Result C (M i) (n i)) :
    Tendsto (fun i ↦ (n i : ℝ)/M i) l atTop := by
  have hr := (tendsto_rpow_atTop (show (0 : ℝ) < 1/16 by norm_num)).comp (loglog_rows hM)
  exact tendsto_atTop_mono' l (h.mono fun _ hi ↦ hi.lower)
    (hr.atTop_div_const (by positivity : (0 : ℝ) < 2^32))

/-- Limits along an arbitrary filter. Either dimension may be prescribed. -/
structure Limits {α : Type*} (l : Filter α) (C : ℝ) (M n : α → ℕ) : Prop where
  rows : Tendsto M l atTop
  columns : Tendsto n l atTop
  expansion : Tendsto (fun i ↦ (n i : ℝ)/M i) l atTop
  ratio : Tendsto (fun i ↦ (M i : ℝ)/n i) l (𝓝 0)
  decay : Tendsto (fun i ↦ distortion C (M i)) l (𝓝 0)
  small : ∀ᶠ i in l, distortion C (M i) ≤ 1/2

theorem limits (hg : Tendsto M l atTop ∨ Tendsto n l atTop)
    (h : ∀ᶠ i in l, Result C (M i) (n i)) : Limits l C M n := by
  have hM := hg.elim id (fun hn ↦ rows_of_columns hn (h.mono fun _ hi ↦ hi.growth))
  have hr := compression_diverges hM h
  have hn : Tendsto n l atTop := by
    refine tendsto_atTop_mono' l ?_ hM
    filter_upwards [h,hr.eventually (eventually_ge_atTop 1)] with i hi he
    have hp : 0 < (M i : ℝ) := by exact_mod_cast hi.positive
    exact Nat.cast_le (α:=ℝ) |>.mp ((one_le_div hp).mp he)
  have hz := distortion_zero C hM
  refine ⟨hM,hn,hr,?_,hz,(hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).mono
    (fun _ hi ↦ hi.le)⟩
  simpa only [Pi.inv_def,inv_div] using hr.inv_tendsto_atTop

/-- The limits concern the actual resized functions for the supplied base signs. -/
theorem signed_limits {D : ℕ} (A : ∀ j E : ℕ, BaseSigns j E) (hD : 0 < D) (hC : 0 ≤ C)
    (h : ∀ᶠ j : ℕ in atTop, ∀ E, minimum j ≤ E → increment D j ∣ E →
      FlatRIP (normalize (A j E)) (baseK E) (C/(4:ℝ)^j)) :
    Limits atTop C id (columns D) ∧ Limits atTop C (rows D) id ∧
    (∀ᶠ r : ℕ in atTop, Certified C r (columns D r)
      (normalize (byRows D r (A (level r) (exponent D r))))) ∧
    (∀ᶠ k : ℕ in atTop, IsSquare (rows D k) ∧ Certified C (rows D k) k
      (normalize (byColumns D k (A (level k) (exponent D k))))) := by
  obtain ⟨hr,hk⟩ := resize_result A hD hC h
  have pr : Limits atTop C id (columns D) :=
    limits (.inl tendsto_id) (hr.mono fun _ hi ↦ hi.1)
  have pk : Limits atTop C (rows D) id :=
    limits (.inr tendsto_id) (hk.mono fun _ hi ↦ hi.2.1)
  refine ⟨pr,pk,?_,?_⟩
  · filter_upwards [hr,pr.small] with r h₁ h₂
    exact Proven.certify h₁ h₂
  · filter_upwards [hk,pk.small] with k h₁ h₂
    exact ⟨h₁.1,Proven.certify h₁.2 h₂⟩

end ExplicitRIP.RipSize.Algorithm.Slow

#print axioms ExplicitRIP.RipSize.Algorithm.Slow.distortion_zero
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.limits
#print axioms ExplicitRIP.RipSize.Algorithm.Slow.signed_limits
