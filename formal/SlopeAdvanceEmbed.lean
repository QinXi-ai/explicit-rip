import SlopeAdvanceLoss
import SlopeGrid

/-! # Embedding three finite alphabets in a slope grid -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω P Q X U V F : Type} [Fintype Ω] [DecidableEq P] [DecidableEq Q]
variable [DecidableEq X] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
variable [Field F] [DecidableEq F] [Fintype F]

/-- The grid bound only pays for the two alphabets actually used by
the shifts. The embeddings are fixed before the weights are chosen. -/
theorem embedded_delete {μ μ₀ : Ω → ℝ} {p : Ω → P} {q : Ω → Q}
    {Z : Ω → X} {u : Ω → U} {v : Ω → V} {N : ℕ} {W a b c τ ε : ℝ}
    (pad : X ↪ F × F) (f : U ↪ F) (g : V ↪ F)
    (hfour : FourLists F N W) (hW : 1 ≤ W)
    (hμ : ∀ x, 0 ≤ μ x) (hle : ∀ x, μ x ≤ μ₀ x) (htotal : ∑ x, μ₀ x ≤ 1)
    (hZ : ∀ x y, p x = p y → Z x = Z y)
    (hqu : ∀ x y, q x = q y → p x = p y ∧ u x = u y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : ∀ i t, jointMass μ p u i t ≤ a * fiberMass μ₀ p i)
    (hq : ∀ i t, jointMass μ q v i t ≤ b * fiberMass μ₀ q i)
    (hpoint : ∀ t, fiberMass μ Z t ≤ c)
    (hτ : 0 < τ) (hNτ : 1 ≤ (N : ℝ)*τ)
    (herr : (Fintype.card U : ℝ)^3 * (Fintype.card V : ℝ)^2 *
      ((N : ℝ)^2/W + N) * c + (2*(Fintype.card V : ℝ)+1)*a + 2*b ≤ ε) :
    ∃ ν : Ω → ℝ, (∀ x, 0 ≤ ν x) ∧ (∀ x, ν x ≤ μ x) ∧
      (∑ x, (μ x - ν x)) ≤ ε ∧
      ∀ t, fiberMass ν (fun x ↦ slope (pad (Z x)) (f (u x)) (g (v x))) t ≤ τ := by
  have h₀ (x) := (hμ x).trans (hle x)
  have hU (x : Ω) : (f ∘ u) x ∈ univ.image f := mem_image_of_mem f (mem_univ _)
  have hV (x : Ω) : (g ∘ v) x ∈ univ.image g := mem_image_of_mem g (mem_univ _)
  obtain ⟨ν,hν,hle',hcost,hcap⟩ := weakcenter_delete (P := p) (Q := q) (X := pad ∘ Z)
    hfour hW hμ hle htotal hU hV (fun x y h ↦ congrArg pad (hZ x y h))
    (fun x y h ↦ ⟨(hqu x y h).1, congrArg f (hqu x y h).2⟩) ha hb hc
    (joint_injection h₀ ha hp f f.injective) (joint_injection h₀ hb hq g g.injective)
    (fiber_injection hc hpoint pad pad.injective) hτ hNτ
  rw [card_image_of_injective _ f.injective, card_image_of_injective _ g.injective,
    card_univ, card_univ] at hcost
  exact ⟨ν,hν,hle',hcost.trans herr,hcap⟩

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.embedded_delete

