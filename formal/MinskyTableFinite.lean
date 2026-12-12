import MinskyTableCode

/-!
# Exact correspondence with a finite control and a finite bank

Projection commutes with each transition, including the two stopping
cases. Consequently the two representations agree at every step count.
-/

namespace ExplicitRIP.Bounded.Machine

variable (M : Machine)

def project : Option (ℕ × Registers) → Option M.finite.State
  | none => none
  | some (a,s) =>
    if ha : a < M.code.length then some (⟨a,ha⟩,M.finite.load s) else none

theorem project_label (a : Fin M.finite.labels) (s : Registers) :
    M.project (some (a.val,s)) = some (a,M.finite.load s) := by
  rw [project,dite_eq_left (show a.val < M.code.length from a.isLt)]

theorem project_valid (a : Fin M.finite.labels) (s : Registers) :
    M.project (M.step (some (a.val,s))) = M.finite.step (some (a,M.finite.load s)) := by
  rw [step,M.raw_code a,FiniteMachine.step]
  cases M.finite.code a with
  | halt => rfl
  | inc r b => exact M.project_label b (incAt s r.val)
  | dec r z b =>
    change M.project (if s r.val = 0 then some (z.val,s) else some (b.val,decAt s r.val)) =
      if s r.val = 0 then some (z,M.finite.load s) else some (b,M.finite.load (decAt s r.val))
    split
    · exact M.project_label z _
    · exact M.project_label b _

theorem project_step (x : Option (ℕ × Registers)) :
    M.project (M.step x) = M.finite.step (M.project x) := by
  rcases x with _ | ⟨a,s⟩
  · rfl
  by_cases ha : a < M.code.length
  · rw [show M.project (some (a,s)) = some (⟨a,ha⟩,M.finite.load s) from M.project_label ⟨a,ha⟩ s]
    exact M.project_valid ⟨a,ha⟩ s
  · have he : M.code[a]? = none := List.getElem?_eq_none (by omega)
    simp only [step,he,project,dite_eq_right ha,FiniteMachine.step]

theorem project_iterate (t : ℕ) (x : Option (ℕ × Registers)) :
    M.project (M.step^[t] x) = M.finite.step^[t] (M.project x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',project_step,ih,Function.iterate_succ_apply']

theorem project_initial (n i j : ℕ) :
    M.project (some (0,input n i j)) = some (M.finite.start,M.finite.initial n i j) := by
  have e : M.finite.load (input n i j) = M.finite.initial n i j := by
    funext r
    simp only [FiniteMachine.load,FiniteMachine.initial]
    cases h : r.val with
    | zero => rfl
    | succ a => cases a with
      | zero => rfl
      | succ a => cases a <;> rfl
  rw [← e]
  exact M.project_label M.finite.start _

theorem finite_outputs_iff (n i j t out : ℕ) :
    M.finite.outputs n i j t out ↔ outputs M n i j t out := by
  unfold FiniteMachine.outputs outputs
  rw [← M.project_initial,← M.project_iterate]
  constructor
  · rintro ⟨a,s,hr,hh,he⟩
    cases hw : M.step^[t] (some (0,input n i j)) with
    | none =>
      rw [hw,project] at hr
      contradiction
    | some w =>
      obtain ⟨b,u⟩ := w
      rw [hw,project] at hr
      split at hr
      · rename_i hb
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        refine ⟨b,u,hw,?_,he⟩
        exact (M.raw_code ⟨b,hb⟩).trans (congrArg some
          ((FiniteInstruction.raw_halt _).mpr hh))
      · contradiction
  · rintro ⟨a,s,hr,hh,he⟩
    have ha : a < M.code.length := List.getElem?_eq_some_iff.mp hh |>.choose
    let b : Fin M.finite.labels := ⟨a,ha⟩
    refine ⟨b,M.finite.load s,?_,?_,he⟩
    · rw [show M.step^[t] (some (0,input n i j)) = some (a,s) from hr]
      exact M.project_label b _
    · exact (FiniteInstruction.raw_halt _).mp
        (Option.some.inj ((M.raw_code b).symm.trans hh))

end ExplicitRIP.Bounded.Machine

#print axioms ExplicitRIP.Bounded.Machine.project_step
#print axioms ExplicitRIP.Bounded.Machine.project_iterate
#print axioms ExplicitRIP.Bounded.Machine.finite_outputs_iff
