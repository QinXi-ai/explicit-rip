import Modulation
import LineEstimate
import LocalScales
import SignMoment

/-!
# Uniform signed Walsh modulation from affine sign bias

All spaces and all pairings are quantified after the threshold on T.
Normalization in the matrix conclusion is by |G|^(1/2) = q. The second
conclusion holds on every affine source of size q, including all lines
of fixed first coordinate, and includes an arbitrary identity factor.
-/

open Filter Finset Real
open scoped Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

/-- The two quantitative local conclusions, with T the number of labels
and q = T^3200. -/
structure LocalBounds {G ι : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Fintype G] [DecidableEq G] [Fintype ι] [DecidableEq ι]
    (T : ℝ) (u : G → ι → EuclideanSpace ℂ ι) : Prop where
  orthogonal : ∀ x, Orthonormal ℂ (u x)
  block : ∀ Q : G →ₗ[ZMod 2] G →ₗ[ZMod 2] ZMod 2, Q.SeparatingLeft →
    ∀ A B : Finset (G × ι),
      (A.card : ℝ) ≤ T^3200 * T^((80 : ℝ)/100) →
      (B.card : ℝ) ≤ T^3200 * T^((80 : ℝ)/100) →
      ‖modulatedRestricted Q u A B‖ ≤ T^(-(8 : ℝ)/1000)
  line : ∀ (H : Submodule (ZMod 2) G) (v : G), ((pts H).card : ℝ) = T^3200 →
    ∀ (I : G → Finset ι) (κ : Type) [Fintype κ] (z : κ → EuclideanSpace ℂ ι),
      (∑ k, ∑ x ∈ pts H + {v}, ∑ i ∈ I x, ‖inner ℂ (u x i) (z k)‖^2) / T^3200 ≤
        (T^((1 : ℝ)/100) * (∑ x ∈ pts H + {v}, ((I x).card : ℝ)) / (T^3200 * T) +
          1/T) * (∑ k, ‖z k‖^2)

private lemma line_scale {T : ℝ} (ht : 0 < T) (x : ℝ) :
    x / (T^3200 * T^((99 : ℝ)/100)) =
    T^((1 : ℝ)/100) * x / (T^3200 * T) := by
  have h : T^((1 : ℝ)/100) * T^((99 : ℝ)/100) = T := by
    rw [← rpow_add ht, show (1 : ℝ)/100+99/100 = 1 by norm_num, rpow_one]
  apply (div_eq_div_iff (mul_pos (pow_pos ht _) (rpow_pos_of_pos ht _)).ne'
    (mul_pos (pow_pos ht _) ht).ne').mpr
  calc
    _ = x * (T^3200 * (T^((1 : ℝ)/100) * T^((99 : ℝ)/100))) := by rw [h]
    _ = _ := by ring

set_option maxRecDepth 4096 in
/-- Uniform in all finite spaces and all signed supports. The single
remaining input is the affine character test for nonempty products
of at most 224 coordinate signs. -/
theorem eventually_local_of_signBias :
    ∀ᶠ T : ℝ in atTop,
      ∀ {G ι : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
        [DecidableEq G] [Fintype ι] [DecidableEq ι] [Nonempty ι],
      (Fintype.card ι : ℝ) = T →
      (Fintype.card G : ℝ) = (T^3200)^2 →
      ∀ (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι),
      (∀ x i, (ε x i)^2 = 1) →
      (∀ l i, ‖w l i‖ = (√(Fintype.card ι : ℝ))⁻¹) →
      Orthonormal ℂ w →
      SignBias ε 224 (T^3200 / T^39) (T^118)⁻¹ →
      LocalBounds T (signColumns ε w) := by
  filter_upwards [eventually_local_scales (signMomentConst_nonneg 111)
    (signMomentConst_nonneg 112), eventually_ge_atTop (1 : ℝ)] with T h hT
  intro G ι _ _ _ _ _ _ _ hi hG ε w he hw ho hb
  obtain ⟨hsc, herr, hline, hM⟩ := h
  have hp := zero_lt_one.trans_le hT
  have hbias (s : ℕ) (hs : s ≤ 118) :
      (T^118)⁻¹ ≤ ((Fintype.card ι : ℝ)^s)⁻¹ := by
    rw [hi]
    simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hp s) (pow_le_pow_right₀ hT hs)
  have hb0 : 0 ≤ (T^118)⁻¹ := inv_nonneg.mpr (pow_pos hp 118).le
  have hl := sign_moment ε w he hw (s := 111) (by decide : 2*111 ≤ 224)
    hb0 (hbias _ (by decide)) hb
  have hr := sign_moment ε w he hw (s := 112) (by decide : 2*112 ≤ 224)
    hb0 (hbias _ (by decide)) hb
  rw [hi] at hl hr
  have hu := signColumns_orthonormal ε w he ho
  refine ⟨hu, ?_, ?_⟩
  · intro Q hQ A B ha hc
    rw [← hG] at hsc
    have hnorm := modulated_norm_sq Q hQ _ hu hsc hl hr A B ha hc
    rw [hG] at hnorm
    exact (sq_le_sq₀ (norm_nonneg _) (rpow_nonneg hp.le _)).mp (hnorm.trans herr)
  · intro H v hcard I κ _ z
    have hsize := hM.trans_eq hcard.symm
    have ht := line_tensor (s := 111) _ (rpow_pos_of_pos hp _) hr hline H v hsize I z
    rw [hcard, line_scale hp] at ht
    exact ht

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.eventually_local_of_signBias
