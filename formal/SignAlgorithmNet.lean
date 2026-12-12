import SignAlgorithmBits
import SignTestNet
import Mathlib.Data.Int.Interval

/-! # Prefix enumeration with the squared norm cut applied at every depth -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {X : Type} [Fintype X] [DecidableEq X]

def prefixes : List X → Finset (X → ℤ)
  | [] => {fun _ ↦ 0}
  | i :: l =>
    let r : ℤ := 8 * Fintype.card X
    (((prefixes l ×ˢ Icc (-r) r).image fun p ↦ Function.update p.1 i p.2)).filter
      fun z ↦ ∑ j, z j ^ 2 ≤ (64 : ℤ) * Fintype.card X

lemma mem_prefixes (l : List X) (z : X → ℤ) :
    z ∈ prefixes l ↔ z ∈ lattice X ∧ ∀ j, j ∉ l → z j = 0 := by
  induction l generalizing z with
  | nil =>
    rw [prefixes,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨mem_lattice.mpr (by simp),fun _ _ ↦ rfl⟩
    · exact fun h ↦ funext fun j ↦ h.2 j (by simp)
  | cons i l ih =>
    rw [prefixes,mem_filter]
    constructor
    · rintro ⟨h,hz⟩
      refine ⟨mem_lattice.mpr (by exact_mod_cast hz),?_⟩
      obtain ⟨⟨w,a⟩,hw,rfl⟩ := mem_image.mp h
      intro j hj
      simp only [List.mem_cons,not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact ((ih _).mp (mem_product.mp hw).1).2 j hj.2
    · rintro ⟨hz,hs⟩
      have hh := mem_lattice.mp hz
      refine ⟨mem_image.mpr ⟨(Function.update z i 0,z i), mem_product.mpr
        ⟨(ih _).mpr ⟨mem_lattice.mpr ?_,?_⟩,mem_Icc.mpr ?_⟩,by simp⟩, by exact_mod_cast hh⟩
      · refine le_trans (sum_le_sum fun j _ ↦ ?_) hh
        by_cases he : j = i
        · simp [he,sq_nonneg]
        · simp [Function.update_of_ne he]
      · intro j hj
        by_cases he : j = i
        · simp [he]
        · simpa [Function.update_of_ne he] using hs j (by simp [hj,he])
      · have hw := (mem_window _ _).mp (Fintype.mem_piFinset.mp (mem_filter.mp hz).1 i)
        push_cast at hw
        exact hw

theorem prefixes_card (l : List X) :
    ((prefixes l).card : ℝ) ≤ exp (65 * Fintype.card X) :=
  (Nat.cast_le.mpr (card_le_card fun _ hz ↦ ((mem_prefixes _ _).mp hz).1)).trans (lattice_card X)

def grid (X : Type) [Fintype X] [LinearOrder X] := prefixes (indices X)

theorem grid_eq (X : Type) [Fintype X] [LinearOrder X] : grid X = lattice X := by
  ext z
  simp [grid,mem_prefixes]

def pairGrid (I R : Type) [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R] :=
  prefixes (indices I ×ˢ indices R)

theorem pairGrid_eq (I R : Type) [Fintype I] [Fintype R] [LinearOrder I] [LinearOrder R] :
    pairGrid I R = lattice (I × R) := by
  ext z
  simp [pairGrid,mem_prefixes,List.mem_product]

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.mem_prefixes
#print axioms ExplicitRIP.SignAlgorithm.prefixes_card
#print axioms ExplicitRIP.SignAlgorithm.grid_eq
