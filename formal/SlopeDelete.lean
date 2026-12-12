import SlopeMass

/-! # Polynomial evaluation with arbitrary prefix dependence -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


variable {Ω I P X Y R : Type} [Fintype Ω] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Mass charged by the union of several events using the same seed.
Every coordinate deletion uses the original subprobability. -/
theorem delete_union [Fintype R] (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (bad : R → I → Ω → Prop) [∀ j i, DecidablePred (bad j i)] (C : R → ℝ)
    (hc : ∀ j, ∑ i, ∑ x with bad j i x, μ x ≤ C j) :
    ∃ ν : I → Ω → ℝ, (∀ i x, 0 ≤ ν i x) ∧ (∀ i x, ν i x ≤ μ x) ∧
    (∀ j i x, bad j i x → ν i x = 0) ∧
      ∑ i, ∑ x, (μ x - ν i x) ≤ ∑ j, C j := by
  classical
  let ν (i : I) (x : Ω) := if ∃ j, bad j i x then 0 else μ x
  refine ⟨ν, fun i x ↦ ?_, fun i x ↦ ?_, fun j i x h ↦ ?_, ?_⟩
  · unfold ν
    split_ifs <;> simp [hn]
  · unfold ν
    split_ifs <;> simp [hn]
  · exact ite_eq_left ⟨j, h⟩
  have hp (j : R) (i : I) (x : Ω) : (0:ℝ) ≤ if bad j i x then μ x else 0 := by
    split_ifs <;> simp [hn]
  calc
    _ ≤ ∑ i, ∑ x, ∑ j, if bad j i x then μ x else 0 := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun x _ ↦ ?_
      unfold ν
      split_ifs with h
      · obtain ⟨j, hj⟩ := h
        rw [sub_zero]
        exact (ite_eq_left hj).symm.trans_le
          (single_le_sum (fun t _ ↦ hp t i x) (mem_univ j))
      rw [sub_self]
      exact sum_nonneg fun j _ ↦ hp j i x
    _ = ∑ j, ∑ i, ∑ x with bad j i x, μ x := by
      rw [sum_comm (s := (univ : Finset R))]
      exact sum_congr rfl fun i _ ↦ by simp only [sum_filter]; exact sum_comm
    _ ≤ _ := sum_le_sum fun j _ ↦ hc j

variable [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
variable [Fintype Y] [DecidableEq Y] {a : ℕ}

/-- Unnormalized cost over a set of seeds. The last term may use a
different absolute input-atom bound at each prefix. -/
def evalCost (I P : Type) [Fintype I] [Fintype P] (a : ℕ) (c τ : ℝ) : ℝ :=
  ((a-1:ℕ):ℝ) + (Fintype.card P : ℝ) *
    ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * τ⁻¹)^a * c)

/-- No exceptional prefix is needed. Apply the code bound to the *joint*
masses, and pay the number of prefixes only in the small second term. -/
theorem prefix_cost (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x ≤ 1)
    (p : Ω → P) (g : Ω → X) (E : I → X → Y) (hE : Recovers E a)
    {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) (hm : ∀ x, fiberMass μ g x ≤ c) :
    ∑ i, ∑ x with over μ p (E i ∘ g) τ x, μ x ≤ evalCost I P a c τ := by
  let D (z : P) (i : I) := univ.filter fun t ↦
    τ * fiberMass μ p z < jointMass μ p (E i ∘ g) z t
  have hz (z : P) : ∑ i, ∑ x with p x = z ∧ over μ p (E i ∘ g) τ x, μ x ≤
      ((a-1:ℕ):ℝ) * fiberMass μ p z +
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * τ⁻¹)^a * c := by
    have h := eval_list_mass E hE (D z) (fun i ↦ over_list hn p (E i ∘ g) hτ z)
      (jointMass μ p g z) (joint_nonneg hn _ _ _) hc
      (fun t ↦ (joint_fiber_le hn p g z t).trans (hm t))
    rw [sum_joint] at h
    refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← weighted_joint μ p g z (fun t ↦ E i t ∈ D z i)]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext x
    rw [mem_filter, mem_filter]
    by_cases hx : p x = z <;> simp [hx, over, D]
  calc
    _ = ∑ z, ∑ i, ∑ x with p x = z ∧ over μ p (E i ∘ g) τ x, μ x := by
      rw [sum_comm (s := (univ : Finset P))]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← sum_fiberwise (univ.filter fun x ↦ over μ p (E i ∘ g) τ x) p μ]
      refine sum_congr rfl fun _ _ ↦ ?_
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext
      simp [and_comm]
    _ ≤ _ := by
      refine (sum_le_sum fun z _ ↦ hz z).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_fiber, sum_const, nsmul_eq_mul, card_univ, evalCost]
      exact add_le_add (mul_le_of_le_one_right (by positivity) hs) le_rfl

section Multiple
variable {A B U : R → Type}
variable [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] [∀ j, Fintype (U j)]
variable [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)] [∀ j, DecidableEq (U j)]
variable [Fintype R]

/-- Simultaneous preparation at all lengths using the same external seed.
The joint mass caps hold for all further deletions. -/
theorem prepare_prefixes (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x ≤ 1)
    (p : ∀ j, Ω → A j) (g : ∀ j, Ω → B j) (E : ∀ j, I → B j → U j)
    {a : R → ℕ} (hE : ∀ j, Recovers (E j) (a j))
    {c τ : R → ℝ} (hc : ∀ j, 0 ≤ c j) (hτ : ∀ j, 0 < τ j)
    (hm : ∀ j t, fiberMass μ (g j) t ≤ c j) :
    ∃ ν : I → Ω → ℝ, (∀ i x, 0 ≤ ν i x) ∧ (∀ i x, ν i x ≤ μ x) ∧
      (∑ i, ∑ x, (μ x - ν i x) ≤ ∑ j, evalCost I (A j) (a j) (c j) (τ j)) ∧
      ∀ i (ξ : Ω → ℝ), (∀ x, ξ x ≤ ν i x) → ∀ j z t,
        jointMass ξ (p j) (E j i ∘ g j) z t ≤ τ j * fiberMass μ (p j) z := by
  obtain ⟨ν,hν,hle,hd,hc'⟩ := delete_union μ hn
    (fun j i ↦ over μ (p j) (E j i ∘ g j) (τ j))
    (fun j ↦ evalCost I (A j) (a j) (c j) (τ j))
    (fun j ↦ prefix_cost μ hn hs (p j) (g j) (E j) (hE j) (hc j) (hτ j) (hm j))
  refine ⟨ν,hν,hle,hc',fun i ξ hξ j z t ↦ ?_⟩
  exact (joint_mono hξ _ _ _ _).trans (after_deletion hn (hle i) (hτ j).le (hd j i) z t)

end Multiple

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.delete_union
#print axioms ExplicitRIP.Slope.prefix_cost
#print axioms ExplicitRIP.Slope.prepare_prefixes
