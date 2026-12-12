import SlopeOutputFinal
import TracePencilSizes

/-!
# Simultaneous list samplers and symmetric projections

The two parts of the construction have matching alphabet sizes. The
sampling estimates are uniform over *every* alphabet of those sizes, so
in particular the node fields of the symmetric pencils can be used.
-/

open Finset Filter ExplicitRIP.Slope ExplicitRIP.TracePencil
open scoped Matrix

namespace ExplicitRIP.Color
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A symmetric projection with an output alphabet of d bits. -/
def Pencil (K : Type) [Field K] [Fintype K] [DecidableEq K] (m d : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra K F),
    Fintype.card F = 2^d ∧
    ∃ B : F → Matrix (Fin m) (Fin m) K, (∀ z, (B z).IsSymm) ∧
      ∀ (T : ℝ), 0 ≤ T → T^3200 = (Fintype.card K : ℝ)^m →
      ∀ (f : (Fin m → K) → (Fin m → K)) (t : K), t ≠ 0 →
      ∀ (S : Finset (Point K m)), S.Nonempty → ∀ (D : F → Finset (Fin m → K)),
        (↑(∑ z, (D z).card) : ℝ) ≤ min (T^3200) (S.card : ℝ) * T^(-(9 : ℝ)/1000) →
        (↑(∑ z, (S.filter fun x ↦ x.2 + f x.1 + t⁻¹ • (B z *ᵥ x.1) ∈ D z).card) : ℝ) /
          ((Fintype.card F : ℝ) * S.card) ≤ (Fintype.card F : ℝ)^(-(4*targetLoss))

private theorem pencil_space {n₀ m J M : ℕ}
    (hj : 0 < J) (hn : J^5 ≤ n₀) (hM : 0 < M) (hbig : 3200000*M ≤ J)
    (hc : Fintype.card K = J^2) (hq : Fintype.card K ^ m = 2^(samplerB J * n₀))
    (hd : M ∣ n₀) (hm : samplerB J * M ∣ m) :
    Pencil K m (n₀ / M) := by
  let r := samplerB J * M
  have hr : 2 ≤ r := by
    unfold r samplerB
    exact (by decide : 2 ≤ 3200000).trans
      ((Nat.le_mul_of_pos_right _ hj).trans (Nat.le_mul_of_pos_right _ hM))
  have hl : samplerB J*n₀ ≤ J^2*m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hq, hc, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  have hx : r ≤ J^2 := by
    rw [show r = J*(3200000*M) by unfold r samplerB; ring, sq]
    exact Nat.mul_le_mul_left _ hbig
  have hs : 3200000*r^2 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < J^2 by positivity)
    calc
      _ ≤ J^2 * (3200000*(J^2)^2) := by gcongr
      _ = samplerB J*J^5 := by unfold samplerB; ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hn).trans hl
  obtain ⟨F, _, _, _, hF, B, hB, h⟩ := exists_projection_of_dvd K hr hm hs
  refine ⟨F,inferInstance,inferInstance,inferInstance,?_,B,hB,?_⟩
  · apply (Nat.pow_left_inj (by omega : r ≠ 0)).mp
    rw [hF, hq, ← pow_mul]
    congr 1
    unfold r
    rw [mul_left_comm, Nat.div_mul_cancel hd]
  · have he : Interpolation.projectionGamma = targetLoss := by
      norm_num [Interpolation.projectionGamma, targetLoss]
    rw [← he]
    exact h

/-- The three color estimates at exactly 4459 growth steps, with a
constant chosen before the fields, the dimensions and all source laws. -/
theorem eventual_color_maps :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ n₀ : ℕ, J^5 ≤ n₀ → samplerM₂ 4459 ∣ n₀ →
        (FirstSampler J n₀ (samplerM₁ 4459) C ∧ SecondSampler J n₀ (samplerM₂ 4459) C) ∧
        ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (m : ℕ),
          Fintype.card K = J^2 → Fintype.card K ^ m = 2^(samplerB J*n₀) →
          samplerB J * samplerM₂ 4459 ∣ m →
          Pencil K m (n₀/samplerM₁ 4459) ∧ Pencil K m (n₀/samplerM₂ 4459) := by
  obtain ⟨C,hC,hr⟩ := sampler_rates_4459
  refine ⟨C,hC,?_⟩
  filter_upwards [hr, eventually_gt_atTop 0, eventually_ge_atTop (3200000*samplerM₂ 4459)]
    with J hs hj hbig
  intro n₀ hn hd
  refine ⟨hs n₀ hn hd, ?_⟩
  intro K _ _ _ m hc hq hm
  have hi : samplerM₁ 4459 ∣ samplerM₂ 4459 := dvd_mul_right _ _
  have he := (Nat.mul_le_mul_left 3200000
    (Nat.le_of_dvd (samplerM₂_pos 4459) hi)).trans hbig
  exact ⟨pencil_space hj hn (samplerM₁_pos 4459) he hc hq (hi.trans hd)
    ((Nat.mul_dvd_mul_left _ hi).trans hm),
    pencil_space hj hn (samplerM₂_pos 4459) hbig hc hq hd hm⟩

end
end ExplicitRIP.Color

#print axioms ExplicitRIP.Color.eventual_color_maps
