import SignAlgorithmMeanCross
import SignTestFamily

/-! # Each deterministically chosen second seed passes every test -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {G N I R : Type} [Fintype G] [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R] [Nonempty N] [Nonempty I] [Nonempty R]
  {l : ℕ}

theorem chooseNext_pass (Y : G → Seeds N I R) (hy : ∀ g, Bounded (seed (Y g)))
    (hn : 65536 * Fintype.card (I × R) ≤ Fintype.card N)
    (hi : (Fintype.card I : ℝ) ≤ exp (Fintype.card R))
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    (hl : 1 + log (Fintype.card I : ℝ) ≤ l) :
    GramTests (net (I × R)) (gramCut N (I × R)) (seed (chooseNext Y l)) ∧
    ∀ g, CrossTests (net R) l (seed (chooseNext Y l)) (seed (Y g)) := by
  refine violations_zero (search_zero (count_correct Y l) ?_)
  simp only [violations,Nat.cast_add,Nat.cast_sum,avg_add]
  exact (add_lt_add (meanGram hn) (meanAll Y hy hi hg hl)).trans (by norm_num)

variable [DecidableEq G]

/-- Process the tail first, then add the head group against the entire
previously constructed family. No sign assignment space is enumerated. -/
def successive (N I R : Type) [Fintype N] [Fintype I] [Fintype R]
    [LinearOrder N] [LinearOrder I] [LinearOrder R] (l : ℕ) :
    List G → G → Seeds N I R
  | [] => fun _ _ _ ↦ false
  | g :: s =>
    let Y := successive N I R l s
    let t := chooseNext (fun a : ↥s.toFinset ↦ Y a.val) l
    Function.update Y g t

theorem successive_pass (s : List G) (hd : s.Nodup)
    (hn : 65536 * Fintype.card (I × R) ≤ Fintype.card N)
    (hi : (Fintype.card I : ℝ) ≤ exp (Fintype.card R))
    (hg : (Fintype.card G : ℝ) ≤ exp (Fintype.card R))
    (hl : 1 + log (Fintype.card I : ℝ) ≤ l) :
    let C := fun g ↦ seed (successive N I R l s g)
    (∀ g ∈ s, GramTests (net (I × R)) (gramCut N (I × R)) (C g)) ∧
    ∀ g ∈ s, ∀ a ∈ s, g ≠ a → CrossTests (net R) l (C g) (C a) := by
  induction s with
  | nil => simp
  | cons g s ih =>
    obtain ⟨hgs,hd⟩ := List.nodup_cons.mp hd
    obtain ⟨hgram,hcross⟩ := ih hd
    let Y (a : ↥s.toFinset) := successive N I R l s a.val
    have hY (a : ↥s.toFinset) : Bounded (seed (Y a)) :=
      bounded_of_gram (gramCut_le_one hn) (hgram _ (List.mem_toFinset.mp a.property))
    have hc : (Fintype.card ↥s.toFinset : ℝ) ≤ exp (Fintype.card R) := by
      rw [Fintype.card_coe]
      exact (Nat.cast_le.mpr (card_le_univ _)).trans hg
    obtain ⟨ht,hτ⟩ := chooseNext_pass Y hY hn hi hc hl
    have hnew : successive N I R l (g :: s) g = chooseNext Y l := by
      rw [successive,Function.update_self]
    have hold (a : G) (ha : a ∈ s) :
        successive N I R l (g :: s) a = successive N I R l s a := by
      have hag : a ≠ g := by rintro rfl; contradiction
      rw [successive,Function.update_of_ne hag]
    dsimp only
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · rwa [hnew]
      · rw [hold a ha]
        exact hgram a ha
    · intro a ha b hb hab
      rcases List.mem_cons.mp ha with rfl|haS <;> rcases List.mem_cons.mp hb with rfl|hbS
      · exact (hab rfl).elim
      · rw [hnew,hold b hbS]
        exact hτ ⟨b,List.mem_toFinset.mpr hbS⟩
      · rw [hold a haS,hnew]
        exact (hτ ⟨a,List.mem_toFinset.mpr haS⟩).swap
      · rw [hold a haS,hold b hbS]
        exact hcross a haS b hbS hab

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.chooseNext_pass
#print axioms ExplicitRIP.SignAlgorithm.successive_pass
