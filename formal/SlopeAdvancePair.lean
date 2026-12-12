import SlopeSmooth

/-!
# Preparing two evaluations with the same seed

Both deletions are measured against the original weights. The two
prefixes, input alphabets and output alphabets may have different types.
-/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω I P Q X Y B C : Type} [Fintype Ω] [Fintype I] [DecidableEq I]
variable [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
variable {a b : ℕ} {c d τ ρ : ℝ}

/-- Prepare the two joint mass bounds using one common remainder. -/
theorem prepare_pair [Fintype P] [Fintype Q] [Fintype X] [Fintype Y]
    [DecidableEq P] [DecidableEq Q] [DecidableEq X] [DecidableEq Y]
    (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x ≤ 1)
    (p : Ω → P) (q : Ω → Q) (g : Ω → X) (f : Ω → Y)
    (E : I → X → B) (D : I → Y → C) (hE : Recovers E a) (hD : Recovers D b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hg : ∀ t, fiberMass μ g t ≤ c) (hf : ∀ t, fiberMass μ f t ≤ d) :
    ∃ ν : I → Ω → ℝ, (∀ i x, 0 ≤ ν i x) ∧ (∀ i x, ν i x ≤ μ x) ∧
      (∑ i, ∑ x, (μ x - ν i x) ≤ evalCost I P a c τ + evalCost I Q b d ρ) ∧
      (∀ i z t, jointMass (ν i) p (E i ∘ g) z t ≤ τ * fiberMass μ p z) ∧
      (∀ i z t, jointMass (ν i) q (D i ∘ f) z t ≤ ρ * fiberMass μ q z) := by
  classical
  let bad (k : Bool) (i : I) (x : Ω) :=
    if k then over μ p (E i ∘ g) τ x else over μ q (D i ∘ f) ρ x
  let cost (k : Bool) := if k then evalCost I P a c τ else evalCost I Q b d ρ
  have hcost (k : Bool) : ∑ i, ∑ x with bad k i x, μ x ≤ cost k := by
    cases k
    · simpa only [bad, cost, Bool.false_eq_true, ↓reduceIte] using
        prefix_cost μ hn hs q f D hD hd hρ hf
    · simpa only [bad, cost, ↓reduceIte] using prefix_cost μ hn hs p g E hE hc hτ hg
  obtain ⟨ν,hν,hle,hdel,hloss⟩ := delete_union μ hn bad cost hcost
  refine ⟨ν,hν,hle,?_,?_,?_⟩
  · simpa only [Fintype.sum_bool, cost, Bool.false_eq_true, ↓reduceIte] using hloss
  · intro i z t
    apply after_deletion hn (hle i) hτ.le _ z t
    simpa only [bad, ↓reduceIte] using hdel true i
  · intro i z t
    apply after_deletion hn (hle i) hρ.le _ z t
    simpa only [bad, Bool.false_eq_true, ↓reduceIte] using hdel false i

/-- With a trivial prefix and the identity input, the preparation gives
both required marginal atom bounds. -/
theorem prepare_initial_pair [DecidableEq Ω]
    (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x ≤ 1) (hm : ∀ x, μ x ≤ c)
    (E : I → Ω → B) (D : I → Ω → C) (hE : Recovers E a) (hD : Recovers D b)
    (hc : 0 ≤ c) (hτ : 0 < τ) (hρ : 0 < ρ) :
    ∃ ν : I → Ω → ℝ, (∀ i x, 0 ≤ ν i x) ∧ (∀ i x, ν i x ≤ μ x) ∧
      (∑ i, ∑ x, (μ x - ν i x) ≤ evalCost I Unit a c τ + evalCost I Unit b c ρ) ∧
      (∀ i t, fiberMass (ν i) (E i) t ≤ τ) ∧ (∀ i t, fiberMass (ν i) (D i) t ≤ ρ) := by
  let p : Ω → Unit := fun _ ↦ ()
  have hid (x : Ω) : fiberMass μ id x ≤ c := by
    unfold fiberMass
    have h : univ.filter (fun y ↦ id y = x) = {x} := by ext; simp
    rw [h, sum_singleton]
    exact hm x
  obtain ⟨ν,hν,hle,hloss,h₁,h₂⟩ :=
    prepare_pair μ hn hs p p id id E D hE hD hc hc hτ hρ hid hid
  refine ⟨ν,hν,hle,hloss,?_,?_⟩
  · intro i t
    have h := h₁ i () t
    simp [jointMass, fiberMass, p] at h
    exact h.trans (mul_le_of_le_one_right hτ.le hs)
  · intro i t
    have h := h₂ i () t
    simp [jointMass, fiberMass, p] at h
    exact h.trans (mul_le_of_le_one_right hρ.le hs)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.prepare_pair
#print axioms ExplicitRIP.Slope.prepare_initial_pair

