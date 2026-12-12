import SignTestBase

/-! # Finite union estimates for tests on a common sample space -/

open Finset

namespace ExplicitRIP.SignTest
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

/-- Failure indicator of an acceptance predicate. -/
def fail (p : Prop) : ℝ := by classical exact if p then 0 else 1

lemma fail_true {p : Prop} (hp : p) : fail p = 0 := by simp [fail, hp]

lemma fail_false {p : Prop} (hp : ¬p) : fail p = 1 := by simp [fail, hp]

lemma fail_nonneg (p : Prop) : 0 ≤ fail p := by unfold fail; split <;> norm_num

lemma fail_mono {p q : Prop} (h : p → q) : fail q ≤ fail p := by
  by_cases hp : p
  · rw [fail_true hp, fail_true (h hp)]
  · rw [fail_false hp]
    unfold fail
    split <;> norm_num

lemma fail_abs (a b : ℝ) : fail (|a| ≤ b) ≤ if b ≤ |a| then (1 : ℝ) else 0 := by
  by_cases h : |a| ≤ b
  · rw [fail_true h]; split <;> norm_num
  · rw [fail_false h, ite_eq_left (le_of_not_ge h)]

lemma avg_fail_and (p q : α → Prop) :
    avg (fun a ↦ fail (p a ∧ q a)) ≤ avg (fun a ↦ fail (p a)) + avg (fun a ↦ fail (q a)) := by
  rw [← avg_add]
  refine avg_mono fun a ↦ ?_
  by_cases h : p a
  · simp [h, fail_true]
  · simp [h, fail_false, fail_nonneg]

lemma avg_fail_forall (p : α → β → Prop) :
    avg (fun a ↦ fail (∀ b, p a b)) ≤ ∑ b, avg (fun a ↦ fail (p a b)) := by
  rw [← avg_sum univ (fun b a ↦ fail (p a b))]
  refine avg_mono fun a ↦ ?_
  by_cases h : ∀ b, p a b
  · rw [fail_true h]
    exact sum_nonneg fun _ _ ↦ fail_nonneg _
  · rw [fail_false h]
    obtain ⟨b, hb⟩ := not_forall.mp h
    rw [← fail_false hb]
    exact single_le_sum (f := fun b ↦ fail (p a b)) (fun _ _ ↦ fail_nonneg _) (mem_univ b)

lemma avg_fail_forall_le (p : α → β → Prop) {b : ℝ}
    (h : ∀ j, avg (fun a ↦ fail (p a j)) ≤ b) :
    avg (fun a ↦ fail (∀ j, p a j)) ≤ Fintype.card β * b := by
  refine (avg_fail_forall p).trans ?_
  simpa using sum_le_sum (s := univ) (fun j _ ↦ h j)

lemma exists_pass [Nonempty α] (p : α → Prop) (h : avg (fun a ↦ fail (p a)) < 1) :
    ∃ a, p a := by
  by_contra! h'
  simp_rw [fun a ↦ fail_false (h' a)] at h
  rw [avg_const] at h
  exact lt_irrefl _ h

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.avg_fail_forall
#print axioms ExplicitRIP.SignTest.exists_pass
