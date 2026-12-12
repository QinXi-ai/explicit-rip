import MinskyFinite

/-!
# A unique halting time and bounds on all intermediate register values

Each instruction increases any given register by at most one.
For any successful run, all earlier states are therefore defined and
every register fits within the largest input plus the elapsed step count.
-/

namespace ExplicitRIP.Bounded.FiniteMachine

variable {F : FiniteMachine} {n i j t u out value : ℕ}

private theorem dead (F : FiniteMachine) (k : ℕ) : F.step^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

private theorem absorbing {x : Option F.State} (h : F.step^[u] x = none) (hu : u ≤ t) :
    F.step^[t] x = none := by
  rw [show t = (t-u)+u by omega,Function.iterate_add_apply,h,dead]

theorem after_halt (h : F.outputs n i j t out) (hu : t < u) :
    F.step^[u] (some (F.start,F.initial n i j)) = none := by
  obtain ⟨a,s,hr,hh,_⟩ := h
  apply absorbing (u:=t+1) _ hu
  rw [Function.iterate_succ_apply',hr,step,hh]

theorem outputs_unique (h : F.outputs n i j t out) (h' : F.outputs n i j u value) :
    t = u ∧ out = value := by
  have e : t = u := by
    by_cases hl : t < u
    · obtain ⟨a,s,hr,_⟩ := h'
      rw [after_halt h hl] at hr
      contradiction
    by_cases hg : u < t
    · obtain ⟨a,s,hr,_⟩ := h
      rw [after_halt h' hg] at hr
      contradiction
    omega
  subst u
  obtain ⟨a,s,hs,_,rfl⟩ := h
  obtain ⟨b,z,hz,_,rfl⟩ := h'
  exact ⟨rfl,congrFun (Prod.mk.inj (Option.some.inj (hs.symm.trans hz))).2 F.output⟩

private theorem initial_le (F : FiniteMachine) (n i j : ℕ) (r : Fin F.slots) :
    F.initial n i j r ≤ max n (max i j) := by
  unfold initial
  split <;> omega

private theorem step_le {a b : Fin F.labels} {s w : F.Bank} {k : ℕ}
    (hs : ∀ r, s r ≤ k) (he : F.step (some (a,s)) = some (b,w)) :
    ∀ r, w r ≤ k+1 := by
  rw [step] at he
  cases hc : F.code a with
  | halt =>
    rw [hc] at he
    contradiction
  | inc r next =>
    rw [hc] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
    intro q
    unfold set
    have hr := hs r
    have hq := hs q
    split <;> omega
  | dec r z pos =>
    rw [hc] at he
    by_cases h : s r = 0
    · simp only [ite_eq_left h] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact fun q ↦ Nat.le_trans (hs q) (Nat.le_succ k)
    · simp only [ite_eq_right h] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      intro q
      unfold set
      have hr := hs r
      have hq := hs q
      split <;> omega

theorem register_bound {a : Fin F.labels} {s : F.Bank}
    (h : F.step^[u] (some (F.start,F.initial n i j)) = some (a,s)) :
    ∀ r, s r ≤ max n (max i j) + u := by
  induction u generalizing a s with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact initial_le _ _ _ _
  | succ u ih =>
    rw [Function.iterate_succ_apply'] at h
    cases e : F.step^[u] (some (F.start,F.initial n i j)) with
    | none =>
      rw [e,step] at h
      contradiction
    | some w =>
      obtain ⟨b,z⟩ := w
      rw [e] at h
      exact step_le (ih e) h

theorem intermediate (h : F.outputs n i j t out) (hu : u ≤ t) :
    ∃ a s, F.step^[u] (some (F.start,F.initial n i j)) = some (a,s) ∧
      ∀ r, s r ≤ max n (max i j) + u := by
  cases e : F.step^[u] (some (F.start,F.initial n i j)) with
  | none =>
    obtain ⟨a,s,hs,_⟩ := h
    rw [absorbing e hu] at hs
    contradiction
  | some w =>
    obtain ⟨a,s⟩ := w
    exact ⟨a,s,rfl,register_bound e⟩

theorem intermediate_sum (h : F.outputs n i j t out) (hu : u ≤ t) :
    ∃ a s, F.step^[u] (some (F.start,F.initial n i j)) = some (a,s) ∧
      ∀ r, s r ≤ n+i+j+u := by
  obtain ⟨a,s,he,hb⟩ := intermediate h hu
  exact ⟨a,s,he,fun r ↦ by have := hb r; omega⟩

end ExplicitRIP.Bounded.FiniteMachine

#print axioms ExplicitRIP.Bounded.FiniteMachine.outputs_unique
#print axioms ExplicitRIP.Bounded.FiniteMachine.register_bound
#print axioms ExplicitRIP.Bounded.FiniteMachine.intermediate
#print axioms ExplicitRIP.Bounded.FiniteMachine.intermediate_sum
