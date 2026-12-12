import SignTestChoose

/-! # The second seed, with explicit finite dimensional hypotheses -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {G N I R : Type} [Fintype N] [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

/-- The two finite families of tests plus normalization and a norm bound. -/
structure FamilyTests (ℓ : ℝ) (C : G → N → I × R → ℝ) : Prop where
  entry : ∀ g n i, C g n i = 1 / √(Fintype.card N : ℝ) ∨
    C g n i = -1 / √(Fintype.card N : ℝ)
  gram : ∀ g, GramTests (net (I × R)) (gramCut N (I × R)) (C g)
  bounded : ∀ g, Bounded (C g)
  cross : ∀ g a, g ≠ a → CrossTests (net R) ℓ (C g) (C a)

theorem FamilyTests.gram_all {C : G → N → I × R → ℝ} {ℓ : ℝ}
    (h : FamilyTests ℓ C) (g : G) (x : I × R → ℝ) :
    |SignTest.gram (C g) x| ≤ 4/3 * gramCut N (I × R) * ∑ i, x i ^ 2 :=
  SignTest.gram_all (h.gram g) x

theorem FamilyTests.entry_abs {C : G → N → I × R → ℝ} {ℓ : ℝ}
    (h : FamilyTests ℓ C) (g : G) (n : N) (i : I × R) :
    |C g n i| = 1 / √(Fintype.card N : ℝ) := by
  rcases h.entry g n i with he | he <;> rw [he, abs_div] <;> simp

/-- A choice of actual bits for every entry of every matrix. -/
theorem bits_exist (G N I R : Type) [Fintype G]
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype R] [DecidableEq R] [Nonempty R]
    (hn : 65536 * (Fintype.card I * Fintype.card R) ≤ Fintype.card N)
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ σ : G → N → I × R → Bool, FamilyTests ℓ (fun g ↦ seed (σ g)) := by
  rw [← Fintype.card_prod] at hn
  obtain ⟨σ,hgram,hcross⟩ := choose_on (univ : Finset G) hn hg hℓ
  refine ⟨σ, ?_, fun g ↦ hgram g (mem_univ _), ?_, ?_⟩
  · intro g n i
    cases h : σ g n i <;> simp [seed, sign, h]
  · exact fun g ↦ bounded_of_gram (gramCut_le_one hn) (hgram g (mem_univ _))
  · exact fun g a ↦ hcross g (mem_univ _) a (mem_univ _)

/-- Existence for arbitrary finite index sets. The size constraints make
the Gram threshold at most one and keep the union over prior matrices small. -/
theorem family_exists (G N I R : Type) [Fintype G]
    [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype R] [DecidableEq R] [Nonempty R]
    (hn : 65536 * (Fintype.card I * Fintype.card R) ≤ Fintype.card N)
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ C : G → N → I × R → ℝ, FamilyTests ℓ C := by
  obtain ⟨σ, hσ⟩ := bits_exist G N I R hn hg hℓ
  exact ⟨_, hσ⟩

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.FamilyTests.gram_all
#print axioms ExplicitRIP.SignTest.bits_exist
#print axioms ExplicitRIP.SignTest.family_exists
