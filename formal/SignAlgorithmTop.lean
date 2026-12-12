import SignTestBase

/-!
# An integer algorithm for the K largest scores

A level contributes the smaller of the count above it and K. Counting
these levels avoids both a comparison oracle for real numbers and a
search over output subsets. The maximum need not be unique.
-/

open Finset

namespace ExplicitRIP.SignAlgorithm

variable {Y : Type}

/-- The sum of the K largest nonnegative integer scores, or of the full
list if it has fewer than K members. -/
def topSum (A : Finset Y) (f : Y → ℕ) (K d : ℕ) :=
  ∑ t ∈ range d, min K (A.filter fun y ↦ t < f y).card

lemma layers {a d : ℕ} (h : a ≤ d) :
    (∑ t ∈ range d, if t < a then (1:ℕ) else 0) = a := by
  have he : (range d).filter (· < a) = range a := by
    ext x
    simp only [mem_filter,mem_range]
    omega
  rw [sum_boole,he,card_range,Nat.cast_id]

theorem le_topSum {A D : Finset Y} {f : Y → ℕ} {K d : ℕ}
    (h : ∀ y ∈ A, f y ≤ d) (hD : D ⊆ A) (hc : D.card ≤ K) :
    ∑ y ∈ D, f y ≤ topSum A f K d := by
  calc
    _ = ∑ t ∈ range d, (D.filter fun y ↦ t < f y).card := by
      simp only [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun y hy ↦ (layers (h _ (hD hy))).symm
    _ ≤ _ := sum_le_sum fun t _ ↦ le_min ((card_filter_le _ _).trans hc)
      (card_le_card (filter_subset_filter _ hD))

private lemma topSum_step [DecidableEq Y] {A : Finset Y} {f : Y → ℕ} {y : Y} {d : ℕ}
    (hy : y ∈ A) (hm : ∀ i ∈ A, f i ≤ f y) (hd : f y ≤ d) (K : ℕ) :
    topSum A f (K+1) d = f y + topSum (A.erase y) f K d := by
  unfold topSum
  conv_rhs => lhs; rw [← layers hd]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t < f y
  · have hp : (A.filter fun i ↦ t < f i) =
        insert y ((A.erase y).filter fun i ↦ t < f i) := by
      have he := filter_insert (fun i ↦ t < f i) y (A.erase y)
      rwa [insert_erase hy, ite_eq_left ht] at he
    rw [hp, card_insert_of_notMem (by simp), ite_eq_left ht]
    omega
  · have h₁ : (A.filter fun i ↦ t < f i) = ∅ :=
      filter_eq_empty_iff.mpr fun _ hi h ↦ ht (h.trans_le (hm _ hi))
    have h₂ : ((A.erase y).filter fun i ↦ t < f i) = ∅ :=
      filter_eq_empty_iff.mpr fun _ hi h ↦ ht (h.trans_le (hm _ (mem_erase.mp hi).2))
    simp [h₁,h₂,ht]

theorem topSum_attained (A : Finset Y) (f : Y → ℕ) (K d : ℕ) (h : ∀ y ∈ A, f y ≤ d) :
    ∃ D ⊆ A, D.card ≤ K ∧ ∑ y ∈ D, f y = topSum A f K d := by
  classical
  induction K generalizing A with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp [topSum]⟩
  | succ K ih =>
    rcases A.eq_empty_or_nonempty with rfl|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [topSum]⟩
    obtain ⟨y,hy,hm⟩ := A.exists_max_image f hn
    obtain ⟨D,hD,hc,he⟩ := ih (A.erase y) (fun _ hi ↦ h _ (mem_erase.mp hi).2)
    have hyn : y ∉ D := fun h ↦ (mem_erase.mp (hD h)).1 rfl
    refine ⟨insert y D, insert_subset hy (hD.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hyn]
      exact Nat.succ_le_succ hc
    · rw [sum_insert hyn, he, topSum_step hy hm (h y hy)]

/-- A deterministic minimizer over any supplied finite enumeration.
The initial point and earlier comparisons fix all ties. -/
def minimize {α : Type} (score : α → ℚ) (init : α) : List α → α
  | [] => init
  | x :: xs => let y := minimize score init xs
               if score x ≤ score y then x else y

theorem minimize_le {α : Type} (score : α → ℚ) (init : α) (xs : List α) :
    ∀ x ∈ xs, score (minimize score init xs) ≤ score x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    simp only [minimize]
    rcases List.mem_cons.mp hx with rfl|h
    · split
      · exact le_rfl
      · exact le_of_not_ge ‹_›
    · split
      · exact le_trans ‹_› (ih x h)
      · exact ih x h

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.le_topSum
#print axioms ExplicitRIP.SignAlgorithm.topSum_attained
#print axioms ExplicitRIP.SignAlgorithm.minimize_le

