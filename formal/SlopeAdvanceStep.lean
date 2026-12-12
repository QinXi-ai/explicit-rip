import SlopeAdvanceEmbed

/-!
# One slope step with fixed evaluations

The previous stage and both evaluation levels may reuse their own
seeds at every length. Their retained weights meet pointwise, so there
is no independence hypothesis for any of the internal quantities.
-/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω I J P X B C U V F : Type} [Fintype Ω] [Fintype I] [Fintype J]
variable [Fintype P] [DecidableEq X] [Fintype B] [Fintype C] [Fintype U] [Fintype V]
variable [Field F] [DecidableEq F] [Fintype F]

/-- A fixed step with two new blocks. The first prefix determines the
previous signal, and adjoining the first block determines the first
shift. All choices of maps are independent of the source law. -/
theorem Smooth.advance {Z : I → J → Ω → X} {a1 a2 d1 d2 N : ℕ}
    {u c L t1 t2 α β W τ ε : ℝ} (h : Smooth Z u c L)
    (p : I → Ω → P) (hZ : ∀ i j x y, p i x = p i y → Z i j x = Z i j y)
    (pad : X ↪ F × F) (f : U ↪ F) (g : V ↪ F)
    (E : I → Ω → B) (D : I → Ω → C) (G : J → B → U) (H : J → C → V)
    (hE : Recovers E a1) (hD : Recovers D a2) (hG : Recovers G d1) (hH : Recovers H d2)
    (hfour : FourLists F N W) (hW : 1 ≤ W) (hu : 0 ≤ u) (hc : 0 ≤ c)
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hα : 0 < α) (hβ : 0 < β)
    (hτ : 0 < τ) (hNτ : 1 ≤ (N : ℝ)*τ)
    (herr : (Fintype.card U : ℝ)^3 * (Fintype.card V : ℝ)^2 *
      ((N : ℝ)^2/W + N) * c + (2*(Fintype.card V : ℝ)+1)*α + 2*β ≤ ε) :
    Smooth (fun i j x ↦ slope (pad (Z i j x)) (f (G j (E i x))) (g (H j (D i x)))) u τ
      (L + (Fintype.card J : ℝ) * (evalCost I Unit a1 u t1 + evalCost I Unit a2 u t2) +
        (Fintype.card I : ℝ) * (evalCost J P d1 t1 α + evalCost J (P × B) d2 t2 β) +
        (Fintype.card I : ℝ) * Fintype.card J * ε) := by
  classical
  intro μ hn hs hm
  obtain ⟨ξ,hξ,hξle,hL,hc₀⟩ := h μ hn hs hm
  obtain ⟨μ₀,hμ₀,hle₀,hA,hmE,hmD⟩ := prepare_initial_pair μ hn hs hm E D hE hD hu ht1 ht2
  let q (i : I) (x : Ω) := (p i x, E i x)
  have hs₀ (i : I) : ∑ x, μ₀ i x ≤ 1 := (sum_le_sum fun x _ ↦ hle₀ i x).trans hs
  have hprep (i : I) := prepare_pair (μ₀ i) (hμ₀ i) (hs₀ i) (p i) (q i) (E i) (D i)
    G H hG hH ht1.le ht2.le hα hβ (hmE i) (hmD i)
  choose μ₁ hμ₁ hle₁ hB hp hq using hprep
  let w (i : I) (j : J) (x : Ω) := min (ξ i j x) (μ₁ i j x)
  have hw (i j x) : 0 ≤ w i j x := le_min (hξ i j x) (hμ₁ i j x)
  have hw₀ (i j x) : w i j x ≤ ξ i j x := min_le_left _ _
  have hw₁ (i j x) : w i j x ≤ μ₁ i j x := min_le_right _ _
  have hqu (i : I) (j : J) (x y : Ω) (he : q i x = q i y) :
      p i x = p i y ∧ (G j ∘ E i) x = (G j ∘ E i) y :=
    ⟨congrArg Prod.fst he, congrArg (G j) (congrArg Prod.snd he)⟩
  have hdel (i : I) (j : J) := embedded_delete (v := H j ∘ D i) pad f g hfour hW (hw i j)
    (fun x ↦ (hw₁ i j x).trans (hle₁ i j x)) (hs₀ i) (hZ i j) (hqu i j) hα.le hβ.le hc
    (fun z t ↦ (joint_mono (hw₁ i j) _ _ z t).trans (hp i j z t))
    (fun z t ↦ (joint_mono (hw₁ i j) _ _ z t).trans (hq i j z t))
    (fun t ↦ (fiber_mono (hw₀ i j) _ t).trans (hc₀ i j t)) hτ hNτ herr
  choose ν hν hνle he hcap using hdel
  refine ⟨ν,hν,fun i j x ↦ (hνle i j x).trans ((hw₀ i j x).trans (hξle i j x)),?_,hcap⟩
  exact advance_loss hξle (fun i j x ↦ (hle₁ i j x).trans (hle₀ i x)) hL hA hB he

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.Smooth.advance

