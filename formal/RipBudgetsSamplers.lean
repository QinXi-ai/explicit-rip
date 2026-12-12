import RipBudgetsPencils

/-! # Color tables and the exact hit estimates used by the line argument -/

open ExplicitRIP.Slope ExplicitRIP.Geometry ExplicitRIP.LineLists

namespace ExplicitRIP.RipSize
noncomputable section

abbrev FirstSeed (j : ℕ) := Fin (K j)
abbrev SecondSeed (j : ℕ) := Fin (L j)
abbrev Alphabet (j E : ℕ) := Fin (U j E)

def firstAtom (j E : ℕ) := atom slopeGamma (n₀ j E)
def secondAtom (j E : ℕ) := atom slopeGamma (samplerB (batch j) * n₀ j E)
def secondCap (j E : ℕ) := (H₂ j E : ℝ)^(1-3*targetLoss/2)

/-- The pencil and table labels are identical, independently of the field
representation selected by the pencil existence proof. -/
structure Colors (F : Type) [Field F] [DecidableEq F] [Fintype F] (c : ℝ) (j E : ℕ) where
  P₁ : PencilData F (FirstColor j E) j E
  P₂ : PencilData F (SecondColor j E) j E
  Z₁ : FirstSeed j → Alphabet j E → FirstColor j E
  Z₂ : SecondSeed j → V F (m j E) → SecondColor j E
  first : FirstHits Z₁ (firstAtom j E) (samplerCap (FirstColor j E)) (c / batch j)
  second : SecondHits Z₂ (secondAtom j E) (secondCap j E) (c / (batch j : ℝ)^3) (U j E)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {j E : ℕ} {c : ℝ}

lemma alphabet_size (j E : ℕ) : Fintype.card (Alphabet j E) ≤ U j E := (Fintype.card_fin _).le

lemma Admissible.second_cap (a : Admissible j E) :
    Fintype.card (FirstSeed j) * samplerCap (SecondColor j E) ≤ secondCap j E := by
  rw [samplerCap, gamma_eq, Fintype.card_fin, Fintype.card_fin, secondCap]
  exact a.union_alphabet

theorem Sources.colors (s : Sources c j E) (hF : Fintype.card F = Q j) :
    Nonempty (Colors F c j E) := by
  obtain ⟨⟨p⟩,⟨q⟩⟩ := s.pencil_pair hF
  obtain ⟨f,hf⟩ := s.first (Alphabet j E) (FirstSeed j) (FirstColor j E)
    (Fintype.card_fin _) (Fintype.card_fin _) (Fintype.card_fin _)
  have hh : Fintype.card (V F (m j E)) = 2^(samplerB (batch j) * n₀ j E) := by
    rw [Fintype.card_fun, Fintype.card_fin, hF, s.admissible.q_sampler]
  obtain ⟨g,hg⟩ := s.second (V F (m j E)) (SecondSeed j) (SecondColor j E) hh
    (Fintype.card_fin _) (Fintype.card_fin _)
  refine ⟨p,q,f,g,?_,?_⟩
  · rw [samplerCap,gamma_eq]; exact hf
  · rw [Fintype.card_fin] at hg
    exact hg

namespace Colors

variable (z : Colors F c j E)

/-- Sum the two symmetric matrices attached to the two colors. -/
def matrix (y : FirstColor j E × SecondColor j E) : Mtx F (m j E) :=
  z.P₁.M y.1 + z.P₂.M y.2

lemma symmetric (y : FirstColor j E × SecondColor j E) : (z.matrix y).IsSymm :=
  (z.P₁.symm y.1).add (z.P₂.symm y.2)

/-- First color sees only the restricted frequency. The full frequency
is available to the second table. -/
def label (a : Admissible j E)
    (index : ∀ g : F, Freq (dirSpace (a.coordinates F) g) ≃ Alphabet j E)
    (g : F) (s : FirstSeed j) (τ : SecondSeed j) (x : V F (m j E)) :
    FirstColor j E × SecondColor j E :=
  (z.Z₁ s (index g (resFreq (dirSpace (a.coordinates F) g) x)), z.Z₂ τ x)

end Colors
end
end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.Sources.colors
#print axioms ExplicitRIP.RipSize.Colors.symmetric
