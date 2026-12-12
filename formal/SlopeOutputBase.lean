import SlopeStages

/-! # Output alphabets and the two list samplers -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

def samplerM₁ (B : ℕ) := 2^B * blockFactor B

def samplerM₂ (B : ℕ) := samplerM₁ B * 3200000

def samplerB (J : ℕ) := 3200000 * J

/-- The map is fixed before choosing a law or any of the seed-dependent lists. -/
def FirstSampler (J n₀ M : ℕ) (C : ℝ) : Prop :=
  ∀ (Ω R Y : Type) [Fintype Ω] [Fintype R] [Fintype Y] [DecidableEq Y],
    Fintype.card Ω = 2^n₀ → Fintype.card R = J^2 → Fintype.card Y = 2^(n₀/M) →
    ∃ Z : R → Ω → Y, ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 →
      (∀ x, μ x ≤ atom slopeGamma n₀) →
      ∀ D : R → Finset Y, (∀ i, ((D i).card : ℝ) ≤ (Fintype.card Y : ℝ)^(1-2*targetLoss)) →
      (∑ i, ∑ x with Z i x ∈ D i, μ x) / (Fintype.card R : ℝ) ≤ C / J

/-- The second map also works with any fixed side information on at most n₀ bits. -/
def SecondSampler (J n₀ M : ℕ) (C : ℝ) : Prop :=
  ∀ (Ω R Y : Type) [Fintype Ω] [Fintype R] [Fintype Y] [DecidableEq Y],
    Fintype.card Ω = 2^(samplerB J*n₀) → Fintype.card R = J^7 →
    Fintype.card Y = 2^(n₀/M) →
    ∃ Z : R → Ω → Y, ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 →
      (∀ x, μ x ≤ atom slopeGamma (samplerB J*n₀)) →
      ∀ (A : Type) [Fintype A], Fintype.card A ≤ 2^n₀ → ∀ (ψ : Ω → A)
        (D : R → A → Finset Y),
      (∀ i a, ((D i a).card : ℝ) ≤ (Fintype.card Y : ℝ)^(1-3*targetLoss/2)) →
      (∑ i, ∑ x with Z i x ∈ D i (ψ x), μ x) / (Fintype.card R : ℝ) ≤ C / J^3

variable {Ω R I K Y : Type} [Fintype Ω] [Fintype R] [Fintype I] [Fintype K] [DecidableEq Y]

/-- An unnormalized estimate for all laws with atom cap u and lists of size at most M. -/
def HitBound (f : R → Ω → Y) (u M L : ℝ) : Prop :=
  ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 → (∀ x, μ x ≤ u) →
  ∀ D : R → Finset Y, (∀ i, ((D i).card : ℝ) ≤ M) →
    (∑ i, ∑ x with f i x ∈ D i, μ x) ≤ L

/-- Truncate the output by a balanced projection, lifting lists through its
entire fibers. Reindexing pairs of seeds preserves the total cost. -/
theorem HasStage.remap [Fintype Y] {m s t : ℕ} {u r L M ε : ℝ}
    (h : HasStage Ω I K m s u r L)
    (hR : Fintype.card R = Fintype.card I * Fintype.card K)
    (hY : Fintype.card Y = 2^t) (ht : t ≤ m)
    (hM : M * (2:ℝ)^(m-t) * atom r m ≤ ε) :
    ∃ f : R → Ω → Y, HitBound f u M (L + Fintype.card R * ε) := by
  obtain ⟨P, X, hp, hx, hd, _, hm, _, Z, _, hsm⟩ := h
  let e : X ≃ Y × Fin (2^(m-t)) := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, hm, hY, mul_comm, Nat.pow_sub_mul_pow 2 ht])
  let a : I × K ≃ R := Fintype.equivOfCardEq (by rw [Fintype.card_prod, hR])
  let f : R → Ω → Y := fun i x ↦ (e (Z (a.symm i).1 (a.symm i).2 x)).1
  refine ⟨f, ?_⟩
  intro μ hn hs hu D hD
  let D' : I → K → Finset X := fun i j ↦
    (D (a (i,j)) ×ˢ (univ : Finset (Fin (2^(m-t))))).map e.symm.toEmbedding
  have hD' (i : I) (j : K) : ((D' i j).card : ℝ) ≤ M * (2:ℝ)^(m-t) := by
    simp only [D', card_map, card_product, card_univ, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (hD _) (by positivity)
  have hhit := smooth_lists hsm (atom_pos r m).le μ hn hs hu D' hD'
  rw [← a.sum_comp, Fintype.sum_prod_type]
  simp only [D', mem_map_equiv, Equiv.symm_symm, mem_product, mem_univ, and_true] at hhit
  simp only [f, Equiv.symm_apply_apply]
  refine hhit.trans (add_le_add_right ?_ _)
  rw [hR, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.HasStage.remap
