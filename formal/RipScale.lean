import RipBase

/-! # Binary dimensions for the adjustable base family

Here J = 2^(40j), E = log₂(T)/100 and D is a fixed positive multiplier
for the sampling divisibility conditions. The ambient field parameter
is m = 3200000 J D t when E = 800 D j J t. The lower bound on E
uses a fixed extra factor over the minimum in the construction.
-/

open Filter

namespace ExplicitRIP.RipSize
noncomputable section

def batch (j : ℕ) : ℕ := 2^(40*j)
def increment (D j : ℕ) : ℕ := 800 * D * j * batch j
def minimum (j : ℕ) : ℕ := 2^(448*j)
def rowBits (j E : ℕ) : ℕ := 960100 * E + 80 * j * batch j + 490 * j
def colBits (j E : ℕ) : ℕ := rowBits j E + 30 * j
def baseK (E : ℕ) : ℕ := 2^(640077 * E)

/-- A flat RIP matrix at one of the base sizes. -/
def BaseAt (C : ℝ) (j E : ℕ) : Prop :=
  ∃ Ψ : Fin (2^rowBits j E) → Fin (2^colBits j E) → ℂ,
    FlatRIP Ψ (baseK E) (C / (4 : ℝ)^j)

/-- The only input from the base construction required for the two
prescribed-dimension results. -/
def BaseFamily (D : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, minimum j ≤ E → increment D j ∣ E → BaseAt C j E

end
end ExplicitRIP.RipSize
