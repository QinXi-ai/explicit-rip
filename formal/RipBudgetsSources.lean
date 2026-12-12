import RipBudgetsInputs
import ColorMaps
import CubicModulation

/-! # Color maps and local modulation at the common integer dimensions -/

open Filter ExplicitRIP.Slope ExplicitRIP.Color

namespace ExplicitRIP.RipSize
noncomputable section

abbrev FreeSpace (F : Type) (j E : ℕ) :=
  (Fin (m j E) → F) × (Fin (m j E) → F)

/-- The field of scalars has the prescribed binary size. -/
theorem Admissible.scalar_field {j E : ℕ} (a : Admissible j E) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (_ : Algebra (ZMod 2) F) (_ : CharP F 2), Fintype.card F = Q j := by
  classical
  let F := GaloisField 2 (80*j)
  let : Fintype F := Fintype.ofFinite F
  have hj := a.pos
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    GaloisField.finrank 2 (by positivity : 80*j ≠ 0), Q_bits]

/-- The dimension threshold is uniform over all field representations. -/
structure Sources (C : ℝ) (j E : ℕ) : Prop where
  admissible : Admissible j E
  first : FirstSampler (batch j) (n₀ j E) (samplerM₁ 4459) C
  second : SecondSampler (batch j) (n₀ j E) (samplerM₂ 4459) C
  pencils : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = Q j →
    Pencil F (m j E) (n₀ j E / samplerM₁ 4459) ∧ Pencil F (m j E) (n₀ j E / samplerM₂ 4459)
  modulation : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F],
    Fintype.card F = Q j →
    ∃ (ι : Type) (_ : Field ι) (_ : Fintype ι) (_ : DecidableEq ι),
      Fintype.card ι = T E ∧ ∃ u : FreeSpace F j E → ι → EuclideanSpace ℂ ι,
        Cubic.RealFlat (T E : ℝ) u ∧ Walsh.LocalBounds (T E : ℝ) u

theorem eventual_sources :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, minimum j ≤ E →
      increment (samplerM₂ 4459) j ∣ E → Sources C j E := by
  obtain ⟨C,hC,hc⟩ := eventual_color_maps
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp hc
  obtain ⟨s,hs⟩ := eventually_atTop.mp Cubic.eventually_modulation_bits
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_admissible, eventually_ge_atTop j₀, eventually_ge_atTop s]
    with j ha hj hj' E hE hd
  have a := ha E hE hd
  obtain ⟨⟨h₁,h₂⟩,hp⟩ := hj₀ (batch j) (hj.trans (batch_ge j)) (n₀ j E)
    a.input_size a.sampler_dvd
  refine ⟨a,h₁,h₂,?_,?_⟩
  · intro F _ _ _ hF
    exact hp F _ hF (by rw [hF]; exact a.q_sampler) a.m_dvd
  · intro F _ _ _ _ hF
    have hh : s ≤ 100*E :=
      (hj'.trans ((minimum_ge j).trans hE)).trans (Nat.le_mul_of_pos_left _ (by decide))
    have hu := hs _ hh (G := FreeSpace F j E) (a.free_card hF)
    simpa only [T, Nat.cast_pow, Nat.cast_ofNat] using hu

end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Admissible.scalar_field
#print axioms ExplicitRIP.RipSize.eventual_sources
