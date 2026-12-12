import TracePencilRate

/-! # A dimension criterion for the symmetric projection estimate

If the length m divides the ground-field dimension d and
d ≥ 3200000 m², the required extension exists and the numerical
condition on its cardinality follows automatically.
-/

open Module ExplicitRIP.Interpolation
open scoped Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

private theorem two_mul_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- A simple sufficient bound that avoids logarithms and limits. -/
theorem size_of_degree (K F : Type) [Field K] [Fintype K] [Field F] [Fintype F]
    [Algebra K F] {m : ℕ} (hm : 1 ≤ m) (hn : 3200000*m ≤ finrank K F) :
    2 + 2*(m : ℝ)^2 ≤ (Fintype.card F : ℝ)^(2*projectionGamma) := by
  have hK : (2 : ℝ) ≤ Fintype.card K := by
    exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card)
  have hpow : 2*(m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast two_mul_le_two_pow hm
  have hn' : 3200000*(m : ℝ) ≤ finrank K F := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ (2*(m : ℝ))^2 := by nlinarith
    _ ≤ ((2 : ℝ)^m)^2 := pow_le_pow_left₀ (by positivity) hpow _
    _ ≤ ((Fintype.card K : ℝ)^m)^2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hK _) _
    _ = (Fintype.card K : ℝ)^((m : ℝ)*2) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := by
      rw [Module.card_eq_pow_finrank (K := K) (V := F), Nat.cast_pow,
        ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hK])
      unfold projectionGamma
      linarith only [hn']

/-- A matrix family from only the ground field, the source dimension
and a divisor m. The auxiliary node field has cardinality |K|^(d/m). -/
theorem exists_projection_of_dvd (K : Type) [Field K] [Fintype K] [DecidableEq K]
    {d m : ℕ} (hm : 2 ≤ m) (hdiv : m ∣ d) (hsize : 3200000*m^2 ≤ d) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra K F),
      Fintype.card F ^ m = Fintype.card K ^ d ∧
      ∃ B : F → Matrix (Fin d) (Fin d) K, (∀ z, (B z).IsSymm) ∧
        ∀ (T : ℝ), 0 ≤ T → T^3200 = (Fintype.card K : ℝ)^d →
        ∀ (f : (Fin d → K) → (Fin d → K)) (t : K), t ≠ 0 →
        ∀ (S : Finset (Point K d)), S.Nonempty → ∀ (D : F → Finset (Fin d → K)),
          (↑(∑ z, (D z).card) : ℝ) ≤ min (T^3200) (S.card : ℝ) * T^(-(9 : ℝ)/1000) →
          (↑(∑ z, (S.filter fun x ↦ x.2 + f x.1 + t⁻¹ • (B z *ᵥ x.1) ∈ D z).card) : ℝ) /
            ((Fintype.card F : ℝ) * S.card) ≤ (Fintype.card F : ℝ)^(-(4*projectionGamma)) := by
  obtain ⟨n, hd⟩ := hdiv
  have hn : 3200000*m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [show m * (3200000*m) = 3200000*m^2 by ring, ← hd]
    exact hsize
  obtain ⟨F, _, _, _, hF⟩ := extension_of_degree K (show 0 < n by omega)
  let := Fintype.ofFinite F
  have hc : Fintype.card F ^ m = Fintype.card K ^ d := by
    rw [Module.card_eq_pow_finrank (K := K) (V := F), ← pow_mul, hF, mul_comm n m, hd]
  obtain ⟨B, hb, h⟩ := exists_symmetric_projection K F (hd.trans (by rw [hF])) hm
  refine ⟨F, inferInstance, inferInstance, inferInstance, hc, B, hb, ?_⟩
  intro T hT he
  exact h T hT (he.trans (by exact_mod_cast hc.symm)) (size_of_degree K F (by omega) (by rwa [hF]))

end
end ExplicitRIP.TracePencil

#print axioms ExplicitRIP.TracePencil.size_of_degree
#print axioms ExplicitRIP.TracePencil.exists_projection_of_dvd
