import SignAlgorithmCounts
import SignTestSupports

/-! # A zero objective supplies all Gram tests and all mask tests -/

open Finset ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

variable {G N I R : Type} [Fintype G] [Fintype N] [Fintype I] [Fintype R]
variable [LinearOrder I] [LinearOrder R] [Nonempty N] [Nonempty R] [Nonempty I]
variable {l : ℕ} {x y : Seeds N I R}

lemma miss_zero {b : Bool} : miss b = 0 ↔ b = true := by cases b <;> simp [miss]

theorem gram_pass (hx : gramErrors x = 0) :
    GramTests (net (I × R)) (gramCut N (I × R)) (seed x) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  rw [gramErrors,pairGrid_eq] at hx
  exact (gramOK_iff x z).mp (miss_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Nat.zero_le _)).mp hx z hz))

omit [Fintype I] [Nonempty I] [Nonempty R] in
lemma choose_assignment {P : Finset I} (u : I → R → ℝ) (hu : ∀ i ∈ P, u i ∈ net R) :
    ∃ w : Assignment R P, ∀ i ∈ P, point (extend w i) = u i := by
  have he (i : ↥P) : ∃ z : ↥(grid R), point z.val = u i.val := by
    obtain ⟨z,hz,h⟩ := mem_image.mp (hu i.val i.property)
    rw [← grid_eq] at hz
    exact ⟨⟨z,hz⟩,h⟩
  choose w hw using he
  refine ⟨w,fun i hi ↦ ?_⟩
  simpa only [extend,dite_eq_left hi] using hw ⟨i,hi⟩

private lemma each_zero {A : Type} [Fintype A] {f : A → ℕ} (h : ∑ x, f x = 0) (x : A) :
    f x = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp h _ (mem_univ x)

omit [Nonempty I] in
theorem cross_pass (h : crossErrors l y x = 0) :
    CrossTests (net R) l (seed x) (seed y) := by
  intro P S M hm u v hu hv
  obtain ⟨a,ha⟩ := choose_assignment u hu
  obtain ⟨d,hd⟩ := choose_assignment v hv
  have he : cross (seed x) (seed y) M u v =
      cross (seed x) (seed y) M (point ∘ extend a) (point ∘ extend d) := by
    refine sum_congr rfl fun e he ↦ ?_
    simp only [Function.comp_apply,ha e.1 (mem_product.mp (hm he)).1,
      hd e.2 (mem_product.mp (hm he)).2]
  rw [he]
  unfold crossErrors at h
  exact (crossOK_iff x y M (extend a) (extend d) P.card S.card l).mp (miss_zero.mp
    (each_zero (each_zero (each_zero (each_zero (each_zero h P) S) a) d) M))

theorem violations_zero {Y : G → Seeds N I R} (h : violations Y l x = 0) :
    GramTests (net (I × R)) (gramCut N (I × R)) (seed x) ∧
    ∀ g, CrossTests (net R) l (seed x) (seed (Y g)) := by
  obtain ⟨h₁,h₂⟩ := Nat.add_eq_zero_iff.mp h
  exact ⟨gram_pass h₁, fun g ↦ cross_pass (each_zero h₂ g)⟩

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.gram_pass
#print axioms ExplicitRIP.SignAlgorithm.cross_pass
#print axioms ExplicitRIP.SignAlgorithm.violations_zero
