import BoundedFin

/-! # Branches with different valid inputs and the least passing index -/

namespace ExplicitRIP.Bounded

variable {I : Type} {x n f : I → ℕ} {p q : I → Prop}

theorem PT.byTest (hp : PB x p)
    (ht : PT (fun i : {i // p i} ↦ x i.val) (fun i ↦ f i.val))
    (hf : PT (fun i : {i // ¬ p i} ↦ x i.val) (fun i ↦ f i.val)) : PT x f := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨u,hu⟩ := hf
  obtain ⟨s,hs⟩ := hp
  refine ⟨.branch s t u, fun i ↦ ?_⟩
  rw [Program.eval, hs]
  by_cases h : p i
  · simpa only [h, ↓reduceIte] using ht ⟨i,h⟩
  · simpa [h] using hu ⟨i,h⟩

theorem PB.byTest (hp : PB x p)
    (ht : PB (fun i : {i // p i} ↦ x i.val) (fun i ↦ q i.val))
    (hf : PB (fun i : {i // ¬ p i} ↦ x i.val) (fun i ↦ q i.val)) : PB x q :=
  PT.byTest hp ht hf

open Classical

private theorem sentinel {m : ℕ} (P : Fin m → Prop) :
    ∃ a : ℕ, a = m ∨ ∃ ha : a < m, P ⟨a,ha⟩ := ⟨m,Or.inl rfl⟩

/-- The first successful index, returning the length when none passes. -/
noncomputable def first {m : ℕ} (P : Fin m → Prop) : ℕ := Nat.find (sentinel P)

theorem first_le {m : ℕ} (P : Fin m → Prop) : first P ≤ m :=
  Nat.find_min' (sentinel P) (Or.inl rfl)

theorem first_le_of {m : ℕ} {P : Fin m → Prop} {a : Fin m} (ha : P a) :
    first P ≤ a.val :=
  Nat.find_min' (sentinel P) (Or.inr ⟨a.isLt,ha⟩)

theorem first_spec {m : ℕ} {P : Fin m → Prop} (h : first P < m) :
    P ⟨first P,h⟩ := by
  have hh : first P = m ∨ ∃ ha : first P < m, P ⟨first P,ha⟩ :=
    Nat.find_spec (sentinel P)
  exact (hh.resolve_left (ne_of_lt h)).choose_spec

theorem PT.pickFin (P : ∀ i, Fin (n i) → Prop) (hn : PT x n)
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (u : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (u j).val) →
      PB y (fun j ↦ P (r j) (u j))) :
    PT x (fun i ↦ first (P i)) := by
  let w : I → ℕ → ℕ := fun i a ↦ if first (P i) < a then first (P i) else n i
  have hw : PT x (fun i ↦ w i (n i)) := by
    refine loop w hn hn ?_ ?_ ?_
    · exact hn.congr fun i ↦ by simp [w]
    · intro i a _
      unfold w
      split
      · exact first_le _
      · exact le_rfl
    · intro J y r hr u hu hl hw
      have hp := h r hr (fun j ↦ ⟨u j,hl j⟩) hu
      have hc := hp.and (hw.eq (hn.pull r hr))
      refine (hc.ite hu hw).congr ?_
      intro j
      by_cases lt : first (P (r j)) < u j
      · have ht := hl j
        simp [w, lt, lt.trans ht |>.ne, Nat.lt_succ_of_lt lt]
      by_cases he : first (P (r j)) = u j
      · have ha : P (r j) ⟨u j,hl j⟩ := by
          have hh := first_spec (P := P (r j)) (he.trans_lt (hl j))
          simpa [he] using hh
        simp [w, he, ha]
      have hg : u j < first (P (r j)) := by omega
      have ha : ¬P (r j) ⟨u j,hl j⟩ :=
        fun hh ↦ hg.not_ge (first_le_of hh)
      simp [w, ha, lt, Nat.not_lt.mpr hg]
  refine hw.congr ?_
  intro i
  unfold w
  have := first_le (P i)
  split <;> omega

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PT.byTest
#print axioms ExplicitRIP.Bounded.PT.pickFin
