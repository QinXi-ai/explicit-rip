import EntryAlgorithmActual
import ResizeAlgorithmResult
import RipConsequences
import RipAlgorithmSizes

/-! # Uniform estimates needed to certify the executable sign tables -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open ExplicitRIP.Slope.Algorithm ExplicitRIP.Slope

set_option autoImplicit false

/-- All fields here are assertions about the already fixed program. -/
structure Checks {j E : ℕ} [NeZero j] [NeZero E] (a : Admissible j E) (c : ℝ) : Prop where
  first : FirstWords 4459 (batch j) (n₀ j E) c
  second : SecondWords 4459 (batch j) (n₀ j E) c
  modulation : Walsh.LocalBounds (T E) (Binary.modColumns (mod_size a))

theorem eventually_checks :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, ∀ [NeZero j] [NeZero E]
      (a : Admissible j E), Checks a c := by
  obtain ⟨c,hc,ht⟩ := rates_4459
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp ht
  have hu : Tendsto (fun i : ℕ ↦ (2:ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp (hu.eventually Binary.eventually_modColumns)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop j₀, eventually_ge_atTop k₀] with j hj hk E _ _ a
  obtain ⟨h₁,h₂⟩ := hj₀ (batch j) (hj.trans (batch_ge j)) (n₀ j E)
    a.input_size a.sampler_dvd
  refine ⟨h₁,h₂,?_⟩
  have hk' : k₀ ≤ 100*E :=
    (hk.trans ((minimum_ge j).trans a.size)).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [T, Nat.cast_pow, Nat.cast_ofNat]
  apply hk₀ (100*E) hk' (mod_size a)
  rw [Binary.card, Nat.cast_pow, Nat.cast_ofNat]

/-- A single integer argument specifies every sign. -/
def fromRows (M : ℕ) : Signs M (columns multiplier M) :=
  byRows multiplier M (base (level M) (exponent multiplier M))

def fromColumns (n : ℕ) : Signs (rows multiplier n) n :=
  byColumns multiplier n (base (level n) (exponent multiplier n))

def TableFamily (C : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, minimum j ≤ E → increment multiplier j ∣ E →
    FlatRIP (normalize (base j E)) (baseK E) (C/(4:ℝ)^j)

theorem resize_family {C : ℝ} (hC : 0 < C) (h : TableFamily C) :
    (∀ᶠ M : ℕ in atTop, Proven C M (columns multiplier M) (normalize (fromRows M))) ∧
    (∀ᶠ n : ℕ in atTop, IsSquare (rows multiplier n) ∧
      Proven C (rows multiplier n) n (normalize (fromColumns n))) :=
  resize_result base (samplerM₂_pos _) hC.le h

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.eventually_checks
#print axioms ExplicitRIP.RipSize.Algorithm.fromRows
#print axioms ExplicitRIP.RipSize.Algorithm.fromColumns
#print axioms ExplicitRIP.RipSize.Algorithm.resize_family
