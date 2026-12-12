import LineListsOne

/-! # Two independent deletion orders on the original support -/

open Finset

namespace ExplicitRIP.LineLists
noncomputable section

variable {V I C H : Type} [AddCommGroup V] [DecidableEq V] [DecidableEq C] [DecidableEq H]

/-- The lists are defined on every right line. They agree within a
coset, and vanish if no present line belongs to that coset. -/
structure Valid (U : AddSubgroup V) (Γ : Finset (V × V)) (eligible : I → Finset (V × V))
    (heavy : I → C → H → Finset V) (f : V → V) (B : C → V → V) (G : H → V → V)
    (R : ℕ) (K₁ K₂ : ℝ) (J₁ : V × V → Finset C) (J₂ : V × V → C → Finset H) : Prop where
  size₁ : ∀ x, ((J₁ x).card : ℝ) ≤ K₁
  size₂ : ∀ x c, ((J₂ x c).card : ℝ) ≤ K₂
  same : ∀ x y, unitRep U x = unitRep U y → J₁ x = J₁ y ∧ J₂ x = J₂ y
  empty : ∀ x, unitRep U x ∉ Γ.image (unitRep U) → J₁ x = ∅ ∧ ∀ c, J₂ x c = ∅
  miss₁ : ∀ i c h z, z ∈ heavy i c h →
    ((fiberLines Γ (eligible i) (label f B G c h) z).filter fun x ↦ c ∉ J₁ x).card < R
  miss₂ : ∀ i c h z, z ∈ heavy i c h →
    ((fiberLines Γ (eligible i) (label f B G c h) z).filter fun x ↦ h ∉ J₂ x c).card < R

variable {U : AddSubgroup V} {Γ : Finset (V × V)}
variable {eligible : I → Finset (V × V)} {heavy : I → C → H → Finset V}
variable {f : V → V} {B : C → V → V} {G : H → V → V} {R M : ℕ}
variable {K₁ K₂ : ℝ} {J₁ : V × V → Finset C} {J₂ : V × V → C → Finset H}

lemma Valid.mono (h : Valid U Γ eligible heavy f B G R K₁ K₂ J₁ J₂) {L₁ L₂ : ℝ}
    (h₁ : K₁ ≤ L₁) (h₂ : K₂ ≤ L₂) : Valid U Γ eligible heavy f B G R L₁ L₂ J₁ J₂ :=
  ⟨fun x ↦ (h.size₁ x).trans h₁, fun x c ↦ (h.size₂ x c).trans h₂,
    h.same, h.empty, h.miss₁, h.miss₂⟩

lemma Valid.shift (h : Valid U Γ eligible heavy f B G R K₁ K₂ J₁ J₂)
    (y p : V) {u : V} (hu : u ∈ U) :
    J₁ (y,p+u) = J₁ (y,p) ∧ J₂ (y,p+u) = J₂ (y,p) :=
  h.same _ _ (unitRep_add U y p hu)

variable [Fintype I] [Fintype C] [Fintype H] [Fintype U]

/-- The second deletion restarts on Γ for each c and can choose its
own order. The first list is shared by every second color. -/
theorem two_lists {budget₁ budget₂ : ℕ → ℝ}
    (Γ : Finset (V × V)) (eligible : I → Finset (V × V))
    (heavy : I → C → H → Finset V) (f : V → V) (B : C → V → V) (G : H → V → V)
    (hM : ∀ i c h, (heavy i c h).card ≤ M) (hR : 0 < R)
    (hfit₁ : Fits C I U M R budget₁) (hfit₂ : Fits H I U M R budget₂)
    (hB : Projection B budget₁ K₁) (hG : Projection G budget₂ K₂)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∃ J₁ J₂, Valid U Γ eligible heavy f B G R (Fintype.card H * K₁) K₂ J₁ J₂ := by
  obtain ⟨J₁,hsize₁,hsame₁,hempty₁,hmiss₁⟩ :=
    one_list Γ eligible heavy f B G hM hR hfit₁ hB hK₁
  have hsecond (c : C) := one_list Γ eligible (fun i h (_ : Unit) ↦ heavy i c h)
    f G (fun _ ↦ B c) (fun i h _ ↦ hM i c h) hR hfit₂ hG hK₂
  choose L hsize₂ hsame₂ hempty₂ hmiss₂ using hsecond
  refine ⟨J₁,fun x c ↦ L c x,hsize₁,?_,?_,?_,hmiss₁,?_⟩
  · intro x c
    simpa using hsize₂ c x
  · intro x y he
    exact ⟨hsame₁ x y he, funext fun c ↦ hsame₂ c x y he⟩
  · intro x he
    exact ⟨hempty₁ x he,fun c ↦ hempty₂ c x he⟩
  · intro i c h z hz
    have he : label f G (fun _ : Unit ↦ B c) h () = label f B G c h := by
      funext x
      exact add_right_comm _ _ _
    simpa only [he] using hmiss₂ c i h () z hz

/-- Both native trace-pencil caps before any optional enlargement. -/
theorem projection_lists {T : ℝ}
    (Γ : Finset (V × V)) (eligible : I → Finset (V × V))
    (heavy : I → C → H → Finset V) (f : V → V) (B : C → V → V) (G : H → V → V)
    (hM : ∀ i c h, (heavy i c h).card ≤ M) (hR : 0 < R)
    (hfit₁ : Fits C I U M R (projectionBudget T)) (hfit₂ : Fits H I U M R (projectionBudget T))
    (hB : Projection B (projectionBudget T) (projectionCap C))
    (hG : Projection G (projectionBudget T) (projectionCap H)) :
    ∃ J₁ J₂, Valid U Γ eligible heavy f B G R
      (Fintype.card H * projectionCap C) (projectionCap H) J₁ J₂ :=
  two_lists Γ eligible heavy f B G hM hR hfit₁ hfit₂ hB hG
    (by unfold projectionCap; positivity) (by unfold projectionCap; positivity)

end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.two_lists
#print axioms ExplicitRIP.LineLists.projection_lists
#print axioms ExplicitRIP.LineLists.Valid.shift

