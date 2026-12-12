import SlopeCode

/-! # Subprobabilities and prefix-dependent lists -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


variable {Ω I X Y P : Type} [Fintype Ω] [DecidableEq P] [DecidableEq X] [DecidableEq Y]

def fiberMass (μ : Ω → ℝ) (f : Ω → P) (z : P) := ∑ x with f x = z, μ x

def jointMass (μ : Ω → ℝ) (f : Ω → P) (g : Ω → X) (z : P) (t : X) :=
  ∑ x with f x = z ∧ g x = t, μ x

theorem fiber_nonneg {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x) (f : Ω → P) (z : P) :
    0 ≤ fiberMass μ f z := sum_nonneg fun x _ ↦ h x

theorem joint_nonneg {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x)
    (f : Ω → P) (g : Ω → X) (z : P) (t : X) :
    0 ≤ jointMass μ f g z t := sum_nonneg fun x _ ↦ h x

theorem fiber_mono {μ ν : Ω → ℝ} (h : ∀ x, μ x ≤ ν x) (f : Ω → P) (z : P) :
    fiberMass μ f z ≤ fiberMass ν f z := sum_le_sum fun x _ ↦ h x

theorem joint_mono {μ ν : Ω → ℝ} (h : ∀ x, μ x ≤ ν x)
    (f : Ω → P) (g : Ω → X) (z : P) (t : X) :
    jointMass μ f g z t ≤ jointMass ν f g z t := sum_le_sum fun x _ ↦ h x

theorem joint_fiber_le {μ : Ω → ℝ} (h : ∀ x, 0 ≤ μ x)
    (f : Ω → P) (g : Ω → X) (z : P) (t : X) :
    jointMass μ f g z t ≤ fiberMass μ g t :=
  sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2.2⟩) (fun x _ _ ↦ h x)

theorem sum_fiber [Fintype P] (μ : Ω → ℝ) (f : Ω → P) :
    ∑ z, fiberMass μ f z = ∑ x, μ x := sum_fiberwise univ f μ

theorem sum_joint [Fintype X] (μ : Ω → ℝ) (f : Ω → P) (g : Ω → X) (z : P) :
    ∑ t, jointMass μ f g z t = fiberMass μ f z := by
  rw [fiberMass, ← sum_fiberwise (univ.filter fun x ↦ f x = z) g μ]
  refine sum_congr rfl fun t _ ↦ ?_
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

theorem weighted_fiber [Fintype P] (μ : Ω → ℝ) (f : Ω → P) (s : P → Prop)
    [DecidablePred s] :
    ∑ x with s (f x), μ x = ∑ z with s z, fiberMass μ f z := by
  rw [← sum_fiberwise (univ.filter fun x ↦ s (f x)) f μ, sum_filter s]
  refine sum_congr rfl fun z _ ↦ ?_
  by_cases h : s z
  · rw [ite_eq_left h]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun hx ↦ hx.symm ▸ h)
  rw [ite_eq_right h]
  refine sum_eq_zero fun x hx ↦ ?_
  obtain ⟨ha, hb⟩ := mem_filter.mp hx
  exact (h (hb ▸ (mem_filter.mp ha).2)).elim

theorem weighted_joint [Fintype X] (μ : Ω → ℝ) (f : Ω → P) (g : Ω → X)
    (z : P) (s : X → Prop) [DecidablePred s] :
    ∑ x with f x = z ∧ s (g x), μ x = ∑ t with s t, jointMass μ f g z t := by
  let ν : Ω → ℝ := fun x ↦ if f x = z then μ x else 0
  have h (t : X) : jointMass μ f g z t = fiberMass ν g t := by
    simp only [fiberMass, ν, ← sum_filter, filter_filter, jointMass]
    congr 1
    ext x
    simp [and_comm]
  simp only [h]
  rw [← weighted_fiber]
  simp only [ν, ← sum_filter, filter_filter]
  congr 1
  ext x
  simp [and_comm]

/-- Deletion with a threshold relative to the original prefix mass. -/
def over (μ : Ω → ℝ) (f : Ω → P) (g : Ω → X) (τ : ℝ) (x : Ω) :=
  τ * fiberMass μ f (f x) < jointMass μ f g (f x) (g x)

instance overDec (μ : Ω → ℝ) (f : Ω → P) (g : Ω → X) (τ : ℝ) (x : Ω) :
    Decidable (over μ f g τ x) := inferInstanceAs (Decidable (_ < _ : Prop))

theorem after_deletion {μ ν : Ω → ℝ} (hn : ∀ x, 0 ≤ μ x) (h : ∀ x, ν x ≤ μ x)
    {f : Ω → P} {g : Ω → X} {τ : ℝ} (hτ : 0 ≤ τ)
    (hdel : ∀ x, over μ f g τ x → ν x = 0) (z : P) (t : X) :
    jointMass ν f g z t ≤ τ * fiberMass μ f z := by
  by_cases ht : jointMass μ f g z t ≤ τ * fiberMass μ f z
  · exact (joint_mono h f g z t).trans ht
  have hz : jointMass ν f g z t = 0 := by
    refine sum_eq_zero fun x hx ↦ hdel x ?_
    obtain ⟨hf, hg⟩ := (mem_filter.mp hx).2
    unfold over
    rw [hf, hg]
    exact lt_of_not_ge ht
  exact hz.trans_le (mul_nonneg hτ (fiber_nonneg hn _ _))

theorem over_list [Fintype X] {μ : Ω → ℝ} (hn : ∀ x, 0 ≤ μ x)
    (f : Ω → P) (g : Ω → X) {τ : ℝ} (hτ : 0 < τ) (z : P) :
    ((univ.filter fun t ↦ τ * fiberMass μ f z < jointMass μ f g z t).card : ℝ) ≤ τ⁻¹ := by
  let D := univ.filter fun t ↦ τ * fiberMass μ f z < jointMass μ f g z t
  have hs : ∑ t ∈ D, jointMass μ f g z t ≤ fiberMass μ f z :=
    (sum_le_univ_sum_of_nonneg (s := D) (joint_nonneg hn f g z)).trans_eq
      (sum_joint μ f g z)
  by_cases hD : D.Nonempty
  · have h := sum_lt_sum_of_nonempty hD
      (fun t ht ↦ (mem_filter.mp ht).2)
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at h
    have hl : (D.card : ℝ)*τ < 1 :=
      lt_of_mul_lt_mul_right (by rw [one_mul]; exact h.trans_le hs) (fiber_nonneg hn _ _)
    simpa only [one_div] using (le_div_iff₀ hτ).mpr hl.le
  change (D.card : ℝ) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hD, card_empty, Nat.cast_zero]
  positivity

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.weighted_joint
#print axioms ExplicitRIP.Slope.after_deletion
#print axioms ExplicitRIP.Slope.over_list
