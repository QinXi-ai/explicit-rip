import EntryAlgorithmFrequency
import PencilAlgorithm
import SlopeAlgorithm

/-! # The two actual color tables and their symmetric pencils -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open ExplicitRIP.LineLists ExplicitRIP.Slope
open ExplicitRIP.Slope.Algorithm

variable {j E : ℕ} [NeZero j] (a : Admissible j E) {c : ℝ}

def shortTable (j E : ℕ) (s : FirstSeed j) (x : Alphabet j E) : FirstColor j E :=
  Slope.Algorithm.first canonical 4459 (batch j) (n₀ j E) s x

def longTable (τ : SecondSeed j) (x : V (Scalar j) (m j E)) : SecondColor j E :=
  Slope.Algorithm.second canonical 4459 (batch j) (n₀ j E) τ (longIndex a x)

def colorPair (g : Scalar j) (s : FirstSeed j) (τ : SecondSeed j)
    (x : V (Scalar j) (m j E)) : FirstColor j E × SecondColor j E :=
  (shortTable j E s (restriction a g x), longTable a τ x)

def colorMatrix (g : Scalar j) (s : FirstSeed j) (τ : SecondSeed j)
    (x : V (Scalar j) (m j E)) : Mtx (Scalar j) (m j E) :=
  let z := colorPair a g s τ x
  firstPencil j E z.1 + secondPencil j E z.2

omit [NeZero j] in
theorem short_hits (hf : FirstWords 4459 (batch j) (n₀ j E) c) :
    FirstHits (shortTable j E) (firstAtom j E) (samplerCap (FirstColor j E)) (c / batch j) := by
  rw [samplerCap,gamma_eq]
  exact hf (Alphabet j E) (FirstSeed j) (FirstColor j E) canonical canonical_valid
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)

omit [NeZero j] in
theorem long_hits (hg : SecondWords 4459 (batch j) (n₀ j E) c) :
    SecondHits (longTable a) (secondAtom j E) (secondCap j E) (c / (batch j : ℝ)^3) (U j E) := by
  have h := hg (V (Scalar j) (m j E)) (SecondSeed j) (SecondColor j E) canonical canonical_valid
    (longIndex a) (Equiv.refl _) (Equiv.refl _)
  rw [Fintype.card_fin] at h
  exact h

def tables (hf : FirstWords 4459 (batch j) (n₀ j E) c)
    (hg : SecondWords 4459 (batch j) (n₀ j E) c) : Colors (Scalar j) c j E :=
  ⟨firstPencilData a, secondPencilData a, shortTable j E, longTable a, short_hits hf,
    long_hits a hg⟩

theorem tables_apply (hf : FirstWords 4459 (batch j) (n₀ j E) c)
    (hg : SecondWords 4459 (batch j) (n₀ j E) c)
    (g : Scalar j) (s : FirstSeed j) (τ : SecondSeed j) (x : V (Scalar j) (m j E)) :
    let z := tables a hf hg
    z.matrix (z.Z₁ s (freqIndex a g (resFreq (dirSpace (a.coordinates (Scalar j)) g) x)),
      z.Z₂ τ x) = colorMatrix a g s τ x := by
  dsimp only
  rw [restriction_eq]
  rfl

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.short_hits
#print axioms ExplicitRIP.RipSize.Algorithm.long_hits
#print axioms ExplicitRIP.RipSize.Algorithm.tables_apply
