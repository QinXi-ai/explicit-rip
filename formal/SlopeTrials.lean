import SlopeLengths

/-! # A uniform bound for the two uses of a block -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


open Filter Real

structure Trial (Ω I J : Type) [Fintype Ω] [Fintype I] [Fintype J]
    (s l₀ w b l A a d : ℕ) : Prop where
  hb : 0 < b
  hI : Fintype.card I ≤ 2^b
  hJ : Fintype.card J ≤ 2^l
  hΩ : Fintype.card Ω ≤ (2^b)^a
  hd : 2^b ≤ (2^l)^d
  first : evalCost I Unit a (atom slopeInput (w*l₀)) (atom slopeInitial b) ≤ w
  second : evalCost J (Fin (2^s)) d (atom slopeInitial b) (atom slopeSigma l) ≤ A

theorem trial_exists {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {s l₀ w b l m k K k' A : ℕ} {c : ℝ}
    (h₀ : 1 ≤ l₀) (hw : 0 < w)
    (hΩ : Fintype.card Ω = 2^(w*l₀)) (hI : Fintype.card I ≤ l₀) (hJ : Fintype.card J ≤ l₀)
    (hk : 0 < k) (hkw : k ∣ w) (hb : b = k*l₀)
    (hk' : k ≤ k') (hA : (k':ℝ)*K ≤ (A:ℝ)*c)
    (hs : 8*s*640000 ≤ 9*b)
    (hm : l₀ ≤ K*m) (hl : 0 < l) (hl' : l ≤ l₀) (hll : c*m ≤ (l:ℝ))
    (hpay : (l₀:ℝ)^2 ≤ (2:ℝ)^((slopeGamma/8)*l₀))
    (hpay' : (l₀:ℝ)^(A+1) ≤ (2:ℝ)^((slopeGamma/8)*l₀))
    (hcap : (l₀:ℝ) ≤ (2:ℝ)^(c*m)) :
    ∃ a d : ℕ, Trial Ω I J s l₀ w b l A a d := by
  have h₁ : l₀ ≤ b := hb.symm ▸ Nat.le_mul_of_pos_left _ hk
  have h₂ : b ≤ k'*l₀ := hb.trans_le (Nat.mul_le_mul_right _ hk')
  obtain ⟨a, ha, haw, hax⟩ := primary_length (l₀ := l₀) hw hk hkw
  rw [← hb] at hax
  obtain ⟨d, hd, hdA, hdb, hd'⟩ := ceiling_length hl (hl'.trans h₁)
    (secondary_length hA h₂ hm hll)
  refine ⟨a,d,h₀.trans h₁, ?_, seed_capacity hJ hcap hll, ?_, ?_,
    first_cost I h₀ hI ha haw hax h₁ hpay,
    second_cost J h₀ hJ hd hdA hd' h₁ hs hpay'⟩
  · exact hI.trans (h₁.trans (Nat.lt_two_pow_self).le)
  · rw [hΩ, ← pow_mul, mul_comm b, hax]
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hdb

theorem trial_sum {L f₁ f₂ g₁ g₂ ε : ℝ} {C w i j A C' : ℕ}
    (hf₁ : f₁ ≤ (w:ℝ)) (hf₂ : f₂ ≤ (w:ℝ))
    (hg₁ : g₁ ≤ (A:ℝ)) (hg₂ : g₂ ≤ (A:ℝ))
    (hε : (j:ℝ)*ε ≤ 1)
    (hL : L ≤ (C:ℝ)*((w:ℝ)*j+i)) (hC : C+2*A+3 ≤ C') :
    L + (j:ℝ)*(f₁+f₂) + (i:ℝ)*(g₁+g₂) + (i:ℝ)*j*ε ≤
      (C':ℝ) * ((w:ℝ)*j+i) := by
  have hf := mul_le_mul_of_nonneg_left (add_le_add hf₁ hf₂) (Nat.cast_nonneg j)
  have hg := mul_le_mul_of_nonneg_left (add_le_add hg₁ hg₂) (Nat.cast_nonneg i)
  have he := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (by positivity))
  push_cast
  linarith only [hf, hg, he, hL, show 0 ≤ (w:ℝ)*j by positivity,
    show 0 ≤ (A:ℝ)*((w:ℝ)*j) by positivity, Nat.cast_nonneg (α := ℝ) i]

theorem initial_stage : StageBound 0 (rate 0) := by
  classical
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_bits_pay 2
    (by norm_num [slopeGamma] : (0:ℝ) < slopeGamma/8)] with l₀ hl hp
  intro w hw _ Ω I J _ _ _ hΩ hI _
  let Y := Fin (2^l₀)
  have hc : Fintype.card Y = 2^l₀ := Fintype.card_fin _
  have hx : Fintype.card Ω ≤ (Fintype.card Y)^w := by
    rw [hc, hΩ, ← pow_mul, mul_comm]
  have hi : Fintype.card I ≤ Fintype.card Y := hc.symm ▸ hI.trans (Nat.lt_two_pow_self).le
  obtain ⟨E,hE⟩ := exists_binary_code hl hc hx hi
  refine ⟨l₀, l₀, le_rfl, by simp, by simp, ?_, Y, Y, inferInstance, inferInstance,
    inferInstance, hc.le, hc, E, (fun i (_:J) ↦ E i), fun _ _ _ _ h ↦ h, ?_⟩
  · rw [show blockFactor 0 = 1 by simp [blockFactor]]
    omega
  rw [rate]
  refine (smooth_base E hE (atom_pos _ _).le (atom_pos _ _)).mono le_rfl le_rfl ?_
  rw [Nat.cast_one, one_mul]
  have hcost := first_cost I hl hI hw le_rfl (show w*l₀ = w*l₀ from rfl) le_rfl hp
  refine (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)).trans ?_
  rw [mul_comm]
  exact le_add_of_nonneg_right (by positivity)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.trial_exists
#print axioms ExplicitRIP.Slope.trial_sum
#print axioms ExplicitRIP.Slope.initial_stage
