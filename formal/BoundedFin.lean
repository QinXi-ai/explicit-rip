import BoundedProgram
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite quantifiers, search and mixed data in bounded programs -/

namespace ExplicitRIP.Bounded

variable {I : Type} {x n k : I → ℕ}

namespace PB

open Classical

theorem allFin (p : ∀ i, Fin (n i) → Prop) (hn : PT x n)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (t j).val) →
      PB y (fun j ↦ p (r j) (t j))) : PB x (fun i ↦ ∀ t, p i t) := by
  let q : I → ℕ → Prop := fun i a ↦ ∀ t, (t : Fin (n i)).val < a → p i t
  let v : I → ℕ → ℕ := fun i a ↦ if q i a then 1 else 0
  have e : ∀ i a (ha : a < n i), q i a ∧ p i ⟨a,ha⟩ ↔ q i (a+1) := by
    intro i a ha
    constructor
    · rintro ⟨h₁,h₂⟩ t ht
      by_cases hl : t.val < a
      · exact h₁ t hl
      have he : t = ⟨a,ha⟩ := Fin.ext (by simp only; omega)
      exact he.symm ▸ h₂
    · intro ht
      exact ⟨fun t hl ↦ ht t (Nat.lt_succ_of_lt hl), ht ⟨a,ha⟩ (Nat.lt_succ_self a)⟩
  have hv : PT x (fun i ↦ v i (n i)) := by
    refine PT.loop v hn (PT.const x 1) ?_ ?_ ?_
    · exact (PT.const x 1).congr fun i ↦ by simp [v,q]
    · intro i t _
      unfold v
      split <;> decide
    · intro J y r hr t ht hl hv
      have hp : PB y (fun j ↦ q (r j) (t j)) :=
        of_iff hv fun j ↦ by simp [v]
      have hs := h r hr (fun j ↦ ⟨t j,hl j⟩) ht
      exact ((hp.and hs).congr (fun j ↦ e _ _ (hl j))).test
  have hp : PB x (fun i ↦ q i (n i)) := of_iff hv fun i ↦ by simp [v]
  exact hp.congr fun _ ↦ ⟨fun hh t ↦ hh t t.isLt, fun hh t _ ↦ hh t⟩

theorem exFin (p : ∀ i, Fin (n i) → Prop) (hn : PT x n)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (t j).val) →
      PB y (fun j ↦ p (r j) (t j))) : PB x (fun i ↦ ∃ t, p i t) := by
  have ha := allFin (fun i t ↦ ¬ p i t) hn (fun r hr t ht ↦ (h r hr t ht).not)
  exact ha.not.congr fun _ ↦ by simp

end PB

namespace PT

theorem findFin (t : ∀ i, Fin (n i)) (hn : PT x n)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (u : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (u j).val) →
      PB y (fun j ↦ u j = t (r j))) : PT x (fun i ↦ (t i).val) := by
  let v : I → ℕ → ℕ := fun i a ↦ if (t i).val < a then (t i).val else n i
  have hv : PT x (fun i ↦ v i (n i)) := by
    refine loop v hn hn ?_ ?_ ?_
    · exact hn.congr fun i ↦ by simp [v]
    · intro i a _
      unfold v
      split
      · exact (t i).isLt.le
      · exact le_rfl
    · intro J y r hr u hu hl hv
      have hp := h r hr (fun j ↦ ⟨u j,hl j⟩) hu
      refine (hp.ite hu hv).congr ?_
      intro j
      simp only [Fin.ext_iff, v]
      split_ifs <;> omega
  exact hv.congr fun i ↦ ite_eq_left (t i).isLt

variable {v : ∀ i, Fin (n i) → Fin (k i)} {t : ∀ i, Fin (n i)}

theorem digit (hv : PT x (fun i ↦ (finFunctionFinEquiv (v i)).val)) (hk : PT x k)
    (hs : PT x (fun i ↦ k i ^ n i)) (ht : PT x (fun i ↦ (t i).val)) :
    PT x (fun i ↦ (v i (t i)).val) := by
  have hpow := hk.pow ht hs (fun i ↦
    Nat.pow_le_pow_right (Nat.zero_lt_of_lt (v i (t i)).isLt) (t i).isLt.le)
  refine ((hv.div hpow).mod hk).congr ?_
  intro i
  change (finFunctionFinEquiv.symm (finFunctionFinEquiv (v i)) (t i)).val = _
  rw [Equiv.symm_apply_apply]

theorem vector (v : ∀ i, Fin (n i) → Fin (k i)) (hn : PT x n) (hk : PT x k)
    (hs : PT x (fun i ↦ k i ^ n i))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (t j).val) →
      PT y (fun j ↦ (v (r j) (t j)).val)) :
    PT x (fun i ↦ (finFunctionFinEquiv (v i)).val) := by
  refine findFin (fun i ↦ finFunctionFinEquiv (v i)) hs ?_
  intro J y r hr u hu
  let w := fun j ↦ finFunctionFinEquiv.symm (u j)
  have hw : PT y (fun j ↦ (finFunctionFinEquiv (w j)).val) :=
    hu.congr fun j ↦ by simp [w]
  refine (PB.allFin (fun j a ↦ (w j a).val = (v (r j) a).val) (hn.pull r hr) ?_).congr ?_
  · intro K z s hsz a ha
    have hr' := hr.pull s hsz
    exact (digit (v := fun l ↦ w (s l)) (t := a) (hw.pull s hsz)
      (hk.pull (r ∘ s) hr') (hs.pull (r ∘ s) hr') ha).eq (h (r ∘ s) hr' a ha)
  · intro j
    rw [← Equiv.symm_apply_eq]
    exact ⟨fun hh ↦ funext fun a ↦ Fin.ext (hh a),
      fun hh a ↦ congrArg Fin.val (congrFun hh a)⟩

end PT
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.allFin
#print axioms ExplicitRIP.Bounded.PT.findFin
#print axioms ExplicitRIP.Bounded.PT.vector
