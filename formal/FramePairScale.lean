import FramePair

/-! # Ordinary pair costs after the two degree estimates -/

open Finset Real

namespace ExplicitRIP.Frame
noncomputable section

/-- A controls each weighted energy relative to the corresponding full input.
For the second table it is the hit probability times the number of seeds. -/
def ordinaryFactor (h ℓ r n A : ℝ) : ℝ :=
  8192 / √h * (2 * ℓ * √(r/n) * √A + √(ℓ/n) * A)

lemma ordinaryFactor_nonneg {h ℓ r n A : ℝ} (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A) :
    0 ≤ ordinaryFactor h ℓ r n A := by unfold ordinaryFactor; positivity

theorem maskBound_scale {h ℓ r n A U V U₀ V₀ Ud Ve : ℝ} (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (hU : U ≤ U₀) (hV : V ≤ V₀) (hd : Ud ≤ A*U₀) (he : Ve ≤ A*V₀) :
    8192 / √h * SignTest.maskBound ℓ r n U Ud V Ve ≤
      ordinaryFactor h ℓ r n A * √U₀ * √V₀ := by
  refine (mul_le_mul_of_nonneg_left (SignTest.maskBound_mono hℓ hU hd hV he)
    (by positivity : 0 ≤ 8192 / √h)).trans_eq ?_
  rw [SignTest.maskBound, ordinaryFactor, sqrt_mul hA, sqrt_mul hA,
    mul_mul_mul_comm (√A) _ (√A), mul_self_sqrt hA]
  ring

/-- With A = C r, both terms have size at most a constant times ℓr/√(hn). -/
theorem ordinaryFactor_le {h ℓ r n C : ℝ} (hℓ : 1 ≤ ℓ) (hC : 0 ≤ C) (hr : 0 ≤ r) :
    ordinaryFactor h ℓ r n (C*r) ≤ 8192 * (2*√C+C) * ℓ * r / (√h*√n) := by
  have hℓ' : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hs : √ℓ ≤ ℓ := sqrt_le_iff.mpr ⟨hℓ', by nlinarith only [hℓ]⟩
  rw [ordinaryFactor, sqrt_mul hC, sqrt_div hr, sqrt_div hℓ']
  have hroot : 2 * ℓ * (√r / √n) * (√C * √r) = 2 * ℓ * √C * r / √n := by
    calc
      _ = 2 * ℓ * √C * (√r * √r) / √n := by ring
      _ = _ := by rw [mul_self_sqrt hr]
  rw [hroot]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (sqrt_nonneg n))
      (mul_nonneg hC hr))) (by positivity : 0 ≤ 8192 / √h)).trans_eq ?_
  rw [div_mul_eq_mul_div]
  ring

variable {S L Z T R N : Type} [Fintype T] [Fintype S] [Fintype L] [Fintype Z]
variable [Fintype R] [Fintype N] [DecidableEq L] [DecidableEq R]
variable {P Q : S → EuclideanSpace ℂ T →ₗ[ℂ] EuclideanSpace ℂ T}
variable {C D : N → L × R → ℝ} {b : ℂ} {h ℓ A U V : ℝ}

theorem ordinary_pair_scale
    (hP : Resolution P) (hQ : Resolution Q) (hc : ∀ s r, Function.Commute (P s) (Q r))
    (hb : ‖b‖ ≤ 2 / √h) (htest : SignTest.CrossTests (SignTest.net R) ℓ C D)
    (hℓ : 1 + log (Fintype.card L:ℝ) ≤ ℓ)
    {M : Z → S → S → Finset (L × L)} {d e : Z → S → L → ℝ}
    (hd : LeftDegree M d) (he : RightDegree M e)
    {u v : S → L → Z → R → EuclideanSpace ℂ T} (hu : InSeed P u) (hv : InSeed Q v)
    (hA : 0 ≤ A) (hU : groupEnergy u ≤ U) (hV : groupEnergy v ≤ V)
    (hUd : degreeEnergy d u ≤ A*U) (hVe : degreeEnergy e v ≤ A*V) :
    ‖pairForm b C D M u (fun _ ↦ v)‖ ≤
      ordinaryFactor h ℓ (Fintype.card R) (Fintype.card N) A * √U * √V :=
  (ordinary_pair hP hQ hc hb htest hℓ hd he hu hv).trans
    (maskBound_scale (by linarith [SignTest.log_card_nonneg L]) hA hU hV hUd hVe)

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.ordinaryFactor_le
#print axioms ExplicitRIP.Frame.ordinary_pair_scale
