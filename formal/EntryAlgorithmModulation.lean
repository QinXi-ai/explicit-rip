import EntryAlgorithmCubic
import EntryAlgorithmWalsh
import EntryAlgorithmSigns

/-! # The modulation sign and the simultaneous local estimates -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


namespace Binary

variable {n r l : ℕ} [NeZero n] [NeZero l] (h : n*r + n*r = 6400*l)

def modulationBit (x : Free (Scalar n) r) (z i : Scalar l) : Bool :=
  decide (parity h x i = pairing l z i)

noncomputable def modColumns : Free (Scalar n) r → Scalar l → EuclideanSpace ℂ (Scalar l) :=
  Walsh.signColumns (modulation h) (columns l)

private lemma signs (a b : ZMod 2) (s : ℝ) :
    (↑((-1:ℝ)^a.val) : ℂ) * (((s⁻¹:ℝ):ℂ) * (if b = 0 then 1 else -1)) =
      if decide (a = b) then (s:ℂ)⁻¹ else -(s:ℂ)⁻¹ := by
  have he : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases he a with rfl|rfl <;> rcases he b with rfl|rfl <;> simp [ZMod.val_one]

theorem modulation_entry (x : Free (Scalar n) r) (z i : Scalar l) :
    modColumns h x z i = entry (Fintype.card (Scalar l)) (modulationBit h x z i) := by
  exact signs _ _ _

theorem modColumns_flat :
    Cubic.RealFlat (Fintype.card (Scalar l)) (modColumns h) := by
  intro x z i
  rw [modulation_entry, entry, Complex.ofReal_inv]
  split <;> simp

/-- The signs computed from the actual label bits can be fixed before all
sets, weights, lines and thresholds in the local estimates are chosen. -/
theorem eventually_modColumns :
    ∀ᶠ t : ℝ in atTop, ∀ {n r l : ℕ} [NeZero n] [NeZero l] (h : n*r + n*r = 6400*l),
      (Fintype.card (Scalar l) : ℝ) = t → Walsh.LocalBounds t (modColumns h) := by
  filter_upwards [Walsh.eventually_local_of_signBias, eventually_ge_atTop ((2:ℝ)^21)]
    with t ht ht'
  intro n r l _ _ h he
  have hcard : (Fintype.card (Free (Scalar n) r) : ℝ) = (t^3200)^2 := by
    rw [← he, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card, card,
      ← pow_mul, ← pow_add, h]
    push_cast
    rw [← pow_mul, ← pow_mul]
    congr 1
    omega
  exact ht he hcard _ _ (Walsh.seedSigns_sq _ _) columns_flat (columns_orthonormal l)
    (modulation_bias h he ht')

end Binary

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.modulation_entry
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.modColumns_flat
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.eventually_modColumns
