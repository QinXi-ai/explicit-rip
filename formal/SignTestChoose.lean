import SignTestAllMasks
import SignTestGramCount
import WeightedMaskSwap

/-! # Selecting normalized sign matrices one at a time -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {G N I R : Type} [Fintype G]
  [Fintype N] [DecidableEq N] [Nonempty N]
  [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype R] [DecidableEq R] [Nonempty R]

theorem next_seed (Y : G → N → I × R → ℝ) (hY : ∀ g, Bounded (Y g))
    (hn : 65536 * Fintype.card (I × R) ≤ Fintype.card N)
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ σ : N → I × R → Bool,
      GramTests (net (I × R)) (gramCut N (I × R)) (seed σ) ∧
      ∀ g, CrossTests (net R) ℓ (seed σ) (Y g) := by
  let p (σ : N → I × R → Bool) := GramTests (net (I × R)) (gramCut N (I × R)) (seed σ)
  let q (σ : N → I × R → Bool) := ∀ g, CrossTests (net R) ℓ (seed σ) (Y g)
  refine exists_pass (fun σ ↦ p σ ∧ q σ) ((avg_fail_and p q).trans_lt ?_)
  exact (add_lt_add (gram_failure N (I × R) hn) (all_cross_failure Y hY hg hℓ)).trans (by norm_num)

theorem choose_on (S : Finset G)
    (hn : 65536 * Fintype.card (I × R) ≤ Fintype.card N)
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    {ℓ : ℝ} (hℓ : 1 + log (Fintype.card I : ℝ) ≤ ℓ) :
    ∃ σ : G → N → I × R → Bool,
      (∀ g ∈ S, GramTests (net (I × R)) (gramCut N (I × R)) (seed (σ g))) ∧
      ∀ g ∈ S, ∀ a ∈ S, g ≠ a → CrossTests (net R) ℓ (seed (σ g)) (seed (σ a)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ ↦ false, by simp⟩
  | @insert g S hgs ih =>
    obtain ⟨σ, hgram, hcross⟩ := ih
    let Y (a : ↥S) := seed (σ a.val)
    have hY (a : ↥S) : Bounded (Y a) :=
      bounded_of_gram (gramCut_le_one hn) (hgram _ a.property)
    have hc : (Fintype.card ↥S : ℝ) ≤ exp (Fintype.card R) := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr (card_le_univ S)).trans hg
    obtain ⟨τ, ht, hτ⟩ := next_seed Y hY hn hc hℓ
    let σ' (a : G) := if a = g then τ else σ a
    have hnew : σ' g = τ := by simp [σ']
    have hold (a : G) (ha : a ∈ S) : σ' a = σ a := by
      have hag : a ≠ g := by rintro rfl; contradiction
      simp [σ', hag]
    refine ⟨σ', ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · rwa [hnew]
      · rw [hold a ha]; exact hgram a ha
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
      · exact (hab rfl).elim
      · rw [hnew, hold b hbS]; exact hτ ⟨b,hbS⟩
      · rw [hold a haS, hnew]; exact (hτ ⟨a,haS⟩).swap
      · rw [hold a haS, hold b hbS]; exact hcross a haS b hbS hab

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.next_seed
#print axioms ExplicitRIP.SignTest.choose_on
