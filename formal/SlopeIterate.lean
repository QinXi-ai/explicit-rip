import SlopeTrials
import SlopeAdvance
import SlopeScale
import SlopePopular
import SlopeRates

/-! # Iterating entropy growth with a uniform cost over all input lengths -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


open Real Filter

section
variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
variable {s l₀ w m ν l l' b₁ b₂ A a₁ a₂ d₁ d₂ N C C' C₀ : ℕ}
variable {W r e c : ℝ}

/-- Apply the two evaluation estimates, the four-list bound and the
corner bound in one step. All choices precede the input law. -/
theorem trial_stage
    (h : HasStage Ω I J m s (atom slopeInput (w*l₀)) r
      ((C:ℝ)*((w:ℝ)*Fintype.card J + Fintype.card I)))
    (scale : StepScale r e C₀ c m ν l l' N W)
    (h₁ : Trial Ω I J s l₀ w b₁ l A a₁ d₁)
    (h₂ : Trial Ω I J (s+b₁) l₀ w b₂ l' A a₂ d₂)
    (hres : (Fintype.card J : ℝ)*atom c m ≤ 1)
    (hC : C+2*A+3 ≤ C') :
    HasStage Ω I J ν (s+b₁+b₂) (atom slopeInput (w*l₀)) (r+e)
      ((C':ℝ)*((w:ℝ)*Fintype.card J + Fintype.card I)) := by
  classical
  let F := GaloisField 2 ν
  let : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2^ν := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      GaloisField.finrank 2 (zero_lt_one.trans scale.hν).ne']
  have sizes := scale.sizes F hF
  have hx := h.advance (r₀ := slopeInitial) (σ := slopeSigma) (e := e) (ε := atom c m)
    hF sizes.fourLists sizes.hW scale.hpad h₁.hb h₂.hb scale.hl scale.hl' scale.hlu scale.hlu'
    h₁.hI h₂.hI h₁.hJ h₂.hJ h₁.hΩ h₂.hΩ h₁.hd h₂.hd (atom_pos _ _).le scale.heavy scale.error
  exact hx.mono (trial_sum h₁.first h₂.first h₁.second h₂.second hres le_rfl hC)

end

private lemma prefix_length {s b : ℕ} (h : 8*s ≤ 9*b) :
    8*(s+b*640000) ≤ 9*(b*640000) := by omega

/-- The upper bound on the padded output length has a bounded additive loss. -/
private lemma length_step {B m ν l₀ C C₀ C' : ℕ}
    (h : l₀ ≤ 2^B*m) (h' : 2^B*m ≤ l₀+C)
    (hp : m ≤ 2*ν) (hg : 2*ν ≤ m+C₀) (hC : C + 2^B*C₀ ≤ C') :
    l₀ ≤ 2^(B+1)*ν ∧ 2^(B+1)*ν ≤ l₀+C' := by
  rw [pow_succ, mul_assoc]
  refine ⟨h.trans (Nat.mul_le_mul_left _ hp), (Nat.mul_le_mul_left _ hg).trans ?_⟩
  rw [Nat.mul_add]
  omega

set_option maxHeartbeats 1000000 in
theorem iterate_stage (B : ℕ) (ih : StageBound B (rate B)) :
    StageBound (B+1) (rate (B+1)) := by
  obtain ⟨C, hC⟩ := ih
  obtain ⟨he, hlo, hhi⟩ := gain_spec B
  obtain ⟨C₀, c, hc, hstep⟩ := eventually_step_scale (rate_range B).1 he hlo hhi
  obtain ⟨M,hM⟩ := eventually_atTop.1 hstep
  obtain ⟨A, hA⟩ := secondary_coeff (blockFactor (B+1)) (2^B) hc
  let C' := C+2*A+3+2^B*C₀
  have hγ : 0 < slopeGamma/8 := div_pos gamma_pos (by norm_num)
  refine ⟨C', ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1, eventually_ge_atTop (2^B*M),
    eventually_bits_pay 2 hγ, eventually_bits_pay (A+1) hγ,
    second_capacity (2^B) (by positivity) hc] with l₀ hold h₀ hlarge hp hp' hseed
  intro w hw hdiv Ω I J _ _ _ hΩ hI hJ
  obtain ⟨m,s,hm,hm₁,hm₂,hs,h⟩ :=
    hold w hw ((block_step_dvd B).trans hdiv) Ω I J hΩ hI hJ
  have hmin := Nat.le_of_mul_le_mul_left (hlarge.trans hm₁) (by positivity : 0 < 2^B)
  obtain ⟨ν, l, l', N, W, scale⟩ := hM m hmin
  have hcap := hseed m hm₁
  let k₁ := blockFactor B * 640000
  let k₂ := blockFactor (B+1)
  let b₁ := k₁*l₀
  let b₂ := k₂*l₀
  have hk : k₂ = k₁*640000 := block_step B
  have hk₁ : 0 < k₁ := Nat.mul_pos (block_pos B) (by decide)
  have hk₂ : 0 < k₂ := block_pos _
  have hd : k₁ ∣ k₂ := ⟨640000,hk⟩
  have heq : b₁ = (blockFactor B*l₀)*640000 := Nat.mul_right_comm _ _ _
  have heq' : b₂ = b₁*640000 := by unfold b₂; rw [hk, Nat.mul_right_comm]
  have hs₁ : 8*s*640000 ≤ 9*b₁ := by
    rw [heq, ← Nat.mul_assoc 9]
    exact Nat.mul_le_mul_right _ hs
  have hs' : 8*(s+b₁) ≤ 9*b₁ := by rw [heq]; exact prefix_length hs
  have hs₂ : 8*(s+b₁)*640000 ≤ 9*b₂ := by
    rw [heq', ← Nat.mul_assoc 9]
    exact Nat.mul_le_mul_right _ hs'
  obtain ⟨a₁,d₁,t₁⟩ := trial_exists h₀ hw hΩ hI hJ hk₁ (hd.trans hdiv)
    (show b₁ = k₁*l₀ from rfl) (Nat.le_of_dvd hk₂ hd) hA hs₁ hm₁ scale.hl
    (scale.hlu.trans (scale.hshort.trans hm)) scale.hll hp hp' hcap
  obtain ⟨a₂,d₂,t₂⟩ := trial_exists h₀ hw hΩ hI hJ hk₂ hdiv
    (show b₂ = k₂*l₀ from rfl) (le_refl k₂) hA hs₂ hm₁ scale.hl'
    (scale.hlu'.trans (scale.hshort.trans hm)) scale.hll' hp hp' hcap
  obtain ⟨hp₁,hp₂⟩ := length_step hm₁ hm₂ scale.hpad scale.hgap
    (show C + 2^B*C₀ ≤ C' from Nat.add_le_add_right (Nat.le_add_right C (2*A) |>.trans
      (Nat.le_add_right _ 3)) _)
  refine ⟨ν, s+b₁+b₂, scale.hshort.trans hm, hp₁, hp₂, ?_, ?_⟩
  · change 8*(s+b₁+b₂) ≤ 9*b₂
    rw [heq']
    exact prefix_length hs'
  rw [rate]
  exact trial_stage h scale t₁ t₂ (residual hJ hcap) (Nat.le_add_right _ _)

theorem all_stages (B : ℕ) : StageBound B (rate B) := by
  induction B with
  | zero => exact initial_stage
  | succ B ih => exact iterate_stage B ih

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.trial_stage
#print axioms ExplicitRIP.Slope.all_stages
