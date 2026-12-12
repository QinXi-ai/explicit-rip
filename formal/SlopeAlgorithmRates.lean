import SlopeAlgorithmOutput
import RestrictedSampling

/-! # Both list-hit estimates for the specified word tables -/

open Filter

namespace ExplicitRIP.Slope.Algorithm

def FirstWords (B J n₀ : ℕ) (C : ℝ) : Prop :=
  ∀ (Ω R Y : Type) [Fintype Ω] [Fintype R] [Fintype Y] [DecidableEq Y],
    ∀ D : Library, Valid D → ∀ (enc : Ω ≃ Word n₀) (eR : R ≃ Fin (J^2))
      (eY : Word (n₀ / samplerM₁ B) ≃ Y),
    Geometry.FirstHits (fun r x ↦ eY (first D B J n₀ (eR r) (enc x)))
      (atom slopeGamma n₀) ((Fintype.card Y : ℝ)^(1-2*targetLoss)) (C/J)

def SecondWords (B J n₀ : ℕ) (C : ℝ) : Prop :=
  ∀ (Ω R Y : Type) [Fintype Ω] [Fintype R] [Fintype Y] [DecidableEq Y],
    ∀ D : Library, Valid D → ∀ (enc : Ω ≃ Word (samplerB J*n₀)) (eR : R ≃ Fin (J^7))
      (eY : Word (n₀ / samplerM₂ B) ≃ Y),
    Geometry.SecondHits (fun r x ↦ eY (second D B J n₀ (eR r) (enc x)))
      (atom slopeGamma (samplerB J*n₀)) ((Fintype.card Y : ℝ)^(1-3*targetLoss/2))
      (C/J^3) (2^n₀)

private lemma first_cost {J : ℕ} (hJ : 0 < J) (B C : ℕ) :
    ((C:ℝ) * ((blockFactor B:ℝ)*J + J) + (J:ℝ)^2 * (1 / (J:ℝ)^3)) / (J:ℝ)^2 ≤
      samplerCost B C / J := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h1 2
  unfold samplerCost
  field_simp
  linarith [show 0 ≤ (C:ℝ) * blockFactor B * (J:ℝ)^2 by positivity]

private lemma second_cost {J : ℕ} (hJ : 0 < J) (B C : ℕ) :
    ((C:ℝ) * (((3200000:ℝ)^2 * J * blockFactor B)*(J:ℝ)^3 + (J:ℝ)^4)
      + (J:ℝ)^7 * (1 / (J:ℝ)^3) + 1 / (J:ℝ)^3 * (J:ℝ)^7) / (J:ℝ)^7 =
      samplerCost B C / (J:ℝ)^3 := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  unfold samplerCost
  field_simp
  ring

theorem WordBound.first_words {B J C n₀ : ℕ} (h : WordBound B J C)
    (hJ : 0 < J) (hM : samplerM₁ B ≤ J) (hn : J^5 ≤ n₀) (hd : samplerM₁ B ∣ n₀) :
    FirstWords B J n₀ (samplerCost B C) := by
  intro Ω R Y _ _ _ _ D hD enc eR eY
  have hR := (Fintype.card_congr eR).trans (Fintype.card_fin _)
  have hY := (Fintype.card_congr eY.symm).trans (Fintype.card_fin _)
  have hJ4 : J ≤ J^4 := by simpa using (Nat.pow_le_pow_right hJ (show 1 ≤ 4 by decide))
  have hlen : n₀ = blockFactor B * (2^B*(n₀/samplerM₁ B)) := by
    rw [← mul_assoc, mul_comm (blockFactor B), ← samplerM₁, Nat.mul_div_cancel' hd]
  have hw : 0 < blockFactor B := by unfold blockFactor slopeSplit; positivity
  have hf := h n₀ (n₀/samplerM₁ B) (blockFactor B) J J hlen
    (sampler_length hn (samplerM₁_pos B) hM) hw dvd_rfl hJ4 hJ4 Ω R Y D hD enc
    (eR.trans (finCongr (by rw [sq]))) eY
  intro μ hnμ hs hm D hD
  have hy : (1:ℝ) ≤ Fintype.card Y := by
    have hy' : 0 < Fintype.card Y := by rw [hY]; positivity
    exact_mod_cast (show 1 ≤ Fintype.card Y from hy')
  have hh := hf μ hnμ hs (fun x ↦ (hm x).trans (sampler_first_atom _)) D
    (fun i ↦ (hD i).trans (Real.rpow_le_rpow_of_exponent_le hy
      (by norm_num [targetLoss])))
  refine (div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  rw [hR, Nat.cast_pow]
  exact first_cost hJ B C

theorem WordBound.second_words {B J C n₀ : ℕ} (h : WordBound B J C)
    (hJ : 25600000 ≤ J) (hM : samplerM₂ B ≤ J) (hn : J^5 ≤ n₀) (hd : samplerM₂ B ∣ n₀) :
    SecondWords B J n₀ (samplerCost B C) := by
  intro Ω R Y _ _ _ _ D hD enc eR eY
  have hR := (Fintype.card_congr eR).trans (Fintype.card_fin _)
  have hj : 0 < J := by omega
  let w := 3200000^2 * J * blockFactor B
  have hw : 0 < w := by unfold w blockFactor slopeSplit; positivity
  have ht := sampler_length hn (samplerM₂_pos B) hM
  have hlen : samplerB J*n₀ = w * (2^B*(n₀/samplerM₂ B)) := by
    calc
      _ = samplerB J * (samplerM₂ B * (n₀/samplerM₂ B)) := by rw [Nat.mul_div_cancel' hd]
      _ = _ := by unfold w samplerB samplerM₂ samplerM₁; ring
  have hf := h (samplerB J*n₀) (n₀/samplerM₂ B) w (J^4) (J^3) hlen
    ht hw (dvd_mul_left _ _) le_rfl (Nat.pow_le_pow_right hj (by decide)) Ω R Y D hD enc
    (eR.trans (finCongr (by rw [← pow_add]))) eY
  intro μ hnμ hs hm A _ hA ψ D hD
  have hh := hf.condition (atom_pos _ _).le (by positivity) (atom_pos 2 n₀)
    μ hnμ hs (fun x ↦ (hm x).trans (sampler_second_atom (by omega) _)) ψ D hD
  have hn' : 3*J ≤ n₀ := by
    have h' := (sampler_length_large hJ ht).trans (Nat.div_le_self n₀ (samplerM₂ B))
    omega
  have hex := mul_le_mul_of_nonneg_right (sampler_exceptional hj hn' hA)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card R))
  refine (div_le_div_of_nonneg_right (hh.trans (add_le_add le_rfl hex))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [hR]
  unfold w
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact second_cost hj B C

/-- The first list-hit probability is O(1/J). The second, even with n₀
bits of side information, is O(1/J³). Both hold uniformly over sufficiently
long input lengths divisible by M₂, with maps independent of all source laws. -/
theorem rates (B : ℕ)
    (hr : 1 - targetLoss ≤ rate B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ n₀ : ℕ, J^5 ≤ n₀ → samplerM₂ B ∣ n₀ →
        FirstWords B J n₀ C ∧
        SecondWords B J n₀ C := by
  obtain ⟨C, hC⟩ := word_bound hr
  refine ⟨samplerCost B C, by unfold samplerCost; positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 25600000, eventually_ge_atTop (samplerM₂ B)]
    with J h hJ hM
  intro n₀ hn hd
  have hdiv : samplerM₁ B ∣ samplerM₂ B := dvd_mul_right _ _
  have hM' := (Nat.le_of_dvd (samplerM₂_pos B) hdiv).trans hM
  exact ⟨h.first_words (by omega) hM' hn (hdiv.trans hd), h.second_words hJ hM hn hd⟩

theorem rates_4459 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ n₀ : ℕ, J^5 ≤ n₀ → samplerM₂ 4459 ∣ n₀ →
        FirstWords 4459 J n₀ C ∧ SecondWords 4459 J n₀ C :=
  rates 4459 rate_4459

theorem FirstWords.toSampler {B J n₀ : ℕ} {C : ℝ} (h : FirstWords B J n₀ C)
    (D : Library) (hD : Valid D) : FirstSampler J n₀ (samplerM₁ B) C := by
  intro Ω R Y _ _ _ _ hΩ hR hY
  exact ⟨_, h Ω R Y D hD
    (Fintype.equivOfCardEq (hΩ.trans (Fintype.card_fin _).symm))
    (Fintype.equivOfCardEq (hR.trans (Fintype.card_fin _).symm))
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans hY.symm))⟩

theorem SecondWords.toSampler {B J n₀ : ℕ} {C : ℝ} (h : SecondWords B J n₀ C)
    (D : Library) (hD : Valid D) : SecondSampler J n₀ (samplerM₂ B) C := by
  intro Ω R Y _ _ _ _ hΩ hR hY
  exact ⟨_, h Ω R Y D hD
    (Fintype.equivOfCardEq (hΩ.trans (Fintype.card_fin _).symm))
    (Fintype.equivOfCardEq (hR.trans (Fintype.card_fin _).symm))
    (Fintype.equivOfCardEq ((Fintype.card_fin _).trans hY.symm))⟩

/-- The original interface follows by supplying a single arithmetic library. -/
theorem sampler_rates_4459 (D : Library) (hD : Valid D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ J : ℕ in atTop,
      ∀ n₀ : ℕ, J^5 ≤ n₀ → samplerM₂ 4459 ∣ n₀ →
        FirstSampler J n₀ (samplerM₁ 4459) C ∧
        SecondSampler J n₀ (samplerM₂ 4459) C := by
  obtain ⟨C,hC,h⟩ := rates_4459
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with J hJ
  intro n₀ hn hd
  obtain ⟨h₁,h₂⟩ := hJ n₀ hn hd
  exact ⟨h₁.toSampler D hD,h₂.toSampler D hD⟩

end ExplicitRIP.Slope.Algorithm

#print axioms ExplicitRIP.Slope.Algorithm.rates_4459
#print axioms ExplicitRIP.Slope.Algorithm.sampler_rates_4459
