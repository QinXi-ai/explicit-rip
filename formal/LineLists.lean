import LineListsMeet

/-!
# Symmetric matrix pencils and line lists

The two matrix families are fixed independently of all supports,
directions, shifts and heavy-label choices. The first list is shared
across tags and the second may depend on the first color.
-/

open ExplicitRIP.Interpolation
open scoped Matrix

namespace ExplicitRIP.LineLists
noncomputable section

section Budget
variable {I C V : Type} [Fintype I] [Fintype C] [AddCommGroup V]

/-- Two finite cardinality checks supply the total projection budget
for all stages of the deletion procedure. -/
theorem projection_fits {U : AddSubgroup V} [Fintype U] {T : ℝ} {M R : ℕ}
    (hT : 0 ≤ T) (hR : 0 < R)
    (hglobal : (↑(Fintype.card C * Fintype.card I * Fintype.card U * M) : ℝ) ≤
      T^3200 * T^(-(9 : ℝ)/1000))
    (hlocal : (↑(Fintype.card C * Fintype.card I * Fintype.card U * Fintype.card U) : ℝ) ≤
      (R : ℝ) * T^(-(9 : ℝ)/1000)) :
    Fits C I U M R (projectionBudget T) :=
  Fits.of_bounds hR (Real.rpow_nonneg hT _) hglobal hlocal

end Budget

section Caps
variable {I C H V : Type} [Fintype C] [Fintype H] [Nonempty C] [Nonempty H]
variable [AddCommGroup V] [DecidableEq V] [DecidableEq C] [DecidableEq H]

/-- The relaxed cap used by the color sampler. -/
def samplerCap (C : Type) [Fintype C] :=
  (Fintype.card C : ℝ)^((1 : ℝ) - 2*projectionGamma)

theorem Valid.sampler {U : AddSubgroup V} {Γ : Finset (V × V)}
    {eligible : I → Finset (V × V)} {heavy : I → C → H → Finset V}
    {f : V → V} {B : C → V → V} {G : H → V → V} {R : ℕ}
    {J₁ : V × V → Finset C} {J₂ : V × V → C → Finset H}
    (v : Valid U Γ eligible heavy f B G R (Fintype.card H * projectionCap C)
      (projectionCap H) J₁ J₂)
    (hgap : (Fintype.card H : ℝ) ≤ (Fintype.card C : ℝ)^(2*projectionGamma)) :
    Valid U Γ eligible heavy f B G R (samplerCap C) (samplerCap H) J₁ J₂ := by
  apply v.mono
  · have hc : 0 < (Fintype.card C : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold projectionCap samplerCap
    refine (mul_le_mul_of_nonneg_right hgap (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hc]
    congr 1
    ring
  · have hh : 1 ≤ (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
    exact Real.rpow_le_rpow_of_exponent_le hh (by unfold projectionGamma; norm_num)

end Caps

/-- Simultaneous choice of the two symmetric families in the original
coordinate space. In particular, changing the support or the tag set
does not change either family. -/
theorem exists_matrix_lists (K C H : Type) [Field K] [DecidableEq K]
    [Field C] [Fintype C] [DecidableEq C] [Algebra K C]
    [Field H] [Fintype H] [DecidableEq H] [Algebra K H] {d m₁ m₂ : ℕ}
    (hd₁ : d = m₁ * Module.finrank K C) (hd₂ : d = m₂ * Module.finrank K H)
    (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    ∃ (B : C → Matrix (Fin d) (Fin d) K) (G : H → Matrix (Fin d) (Fin d) K),
      (∀ c, (B c).IsSymm) ∧ (∀ h, (G h).IsSymm) ∧
      ∀ (T : ℝ), 0 ≤ T → T^3200 = (Fintype.card C : ℝ)^m₁ →
        T^3200 = (Fintype.card H : ℝ)^m₂ →
        2 + 2*(m₁ : ℝ)^2 ≤ (Fintype.card C : ℝ)^(2*projectionGamma) →
        2 + 2*(m₂ : ℝ)^2 ≤ (Fintype.card H : ℝ)^(2*projectionGamma) →
      ∀ (t : K), t ≠ 0 → ∀ (I : Type) [Fintype I]
        (U : AddSubgroup (Fin d → K)) [Fintype U]
        (Γ : Finset ((Fin d → K) × (Fin d → K)))
        (eligible : I → Finset ((Fin d → K) × (Fin d → K)))
        (heavy : I → C → H → Finset (Fin d → K)) (f : (Fin d → K) → Fin d → K)
        (M R : ℕ), (∀ i c h, (heavy i c h).card ≤ M) → 0 < R →
        Fits C I U M R (projectionBudget T) → Fits H I U M R (projectionBudget T) →
      ∃ J₁ J₂, Valid U Γ eligible heavy f
        (fun c y ↦ t⁻¹ • (B c *ᵥ y)) (fun h y ↦ t⁻¹ • (G h *ᵥ y)) R
        (Fintype.card H * projectionCap C) (projectionCap H) J₁ J₂ := by
  obtain ⟨B,hsB,hB⟩ := exists_projection K C hd₁ hm₁
  obtain ⟨G,hsG,hG⟩ := exists_projection K H hd₂ hm₂
  refine ⟨B,G,hsB,hsG,?_⟩
  intro T hT he₁ he₂ hsize₁ hsize₂ t ht I _ U _ Γ eligible heavy f M R hM hR hfit₁ hfit₂
  exact projection_lists Γ eligible heavy f _ _ hM hR hfit₁ hfit₂
    (hB T hT he₁ hsize₁ t ht) (hG T hT he₂ hsize₂ t ht)

end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.projection_fits
#print axioms ExplicitRIP.LineLists.Valid.sampler
#print axioms ExplicitRIP.LineLists.exists_matrix_lists

