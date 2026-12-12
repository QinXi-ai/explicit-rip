import LineListsBase

/-!
# Projection inequalities and simultaneous suggestions

One projection estimate per second color bounds the number of first
colors suggested by at least one second color. The matrix theorem
provides these inequalities for all shifts and all nonzero scalars.
-/

open Finset ExplicitRIP.Interpolation
open scoped Matrix

namespace ExplicitRIP.LineLists
noncomputable section

variable {V C H : Type} [AddCommGroup V] [DecidableEq V] [Fintype C]

/-- Unnormalized form of the projection inequality. -/
def Projection (B : C → V → V) (budget : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ (f : V → V) (S : Finset (V × V)), S.Nonempty → ∀ D : C → Finset V,
    (↑(∑ c, (D c).card) : ℝ) ≤ budget S.card →
    (↑(∑ c, (S.filter fun x ↦ x.2 + f x.1 + B c x.1 ∈ D c).card) : ℝ) ≤ (S.card : ℝ)*K

/-- The shift f absorbs the term depending on the right class. -/
def label (f : V → V) (B : C → V → V) (G : H → V → V) (c : C) (h : H) (x : V × V) :=
  x.2 + f x.1 + B c x.1 + G h x.1

omit [DecidableEq V] [Fintype C] in
lemma label_rep (U : AddSubgroup V) (f : V → V) (B : C → V → V) (G : H → V → V)
    (c : C) (h : H) (x : V × V) :
    label f B G c h (unitRep U x) = label f B G c h x + ((unitRep U x).2 - x.2) := by
  simp only [label, unitRep_fst]
  abel

section Suggestions
variable [Fintype H] [DecidableEq C] {B : C → V → V} {budget : ℕ → ℝ} {K : ℝ}

/-- First colors occurring in some projected list at x. -/
def suggestions (f : V → V) (B : C → V → V) (G : H → V → V)
    (D : C → H → Finset V) (x : V × V) :=
  univ.biUnion fun h ↦ univ.filter fun c ↦ label f B G c h x ∈ D c h

lemma mem_suggestions {f : V → V} {G : H → V → V} {D : C → H → Finset V}
    {x : V × V} {c : C} {h : H} (hx : label f B G c h x ∈ D c h) :
    c ∈ suggestions f B G D x :=
  mem_biUnion.mpr ⟨h, mem_univ _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

theorem Projection.suggestions_sum (hB : Projection B budget K)
    (f : V → V) (G : H → V → V) (S : Finset (V × V)) (hS : S.Nonempty)
    (D : C → H → Finset V) (hD : ∀ h, (↑(∑ c, (D c h).card) : ℝ) ≤ budget S.card) :
    (↑(∑ x ∈ S, (suggestions f B G D x).card) : ℝ) ≤
      (S.card : ℝ) * (Fintype.card H * K) := by
  have hfix (h : H) :
      (↑(∑ c, (S.filter fun x ↦ label f B G c h x ∈ D c h).card) : ℝ) ≤
      (S.card : ℝ) * K := by
    have he (c : C) (x : V × V) :
        x.2 + (f x.1 + G h x.1) + B c x.1 = label f B G c h x := by
      rw [← add_assoc, add_right_comm, label]
    simpa only [he] using hB (fun y ↦ f y + G h y) S hS (fun c ↦ D c h) (hD h)
  have hcount : (∑ x ∈ S, (suggestions f B G D x).card) ≤
      ∑ h, ∑ c, (S.filter fun x ↦ label f B G c h x ∈ D c h).card := by
    unfold suggestions
    refine (sum_le_sum fun _ _ ↦ card_biUnion_le).trans ?_
    rw [sum_comm (s := S)]
    refine sum_le_sum fun h _ ↦ le_of_eq ?_
    simp only [card_filter]
    exact sum_comm
  refine (Nat.cast_le.mpr hcount).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun h _ ↦ hfix h).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_left_comm]

theorem Projection.small_suggestions (hB : Projection B budget K)
    (f : V → V) (G : H → V → V) (S : Finset (V × V)) (hS : S.Nonempty)
    (D : C → H → Finset V) (hD : ∀ h, (↑(∑ c, (D c h).card) : ℝ) ≤ budget S.card) :
    ∃ x ∈ S, ((suggestions f B G D x).card : ℝ) ≤ Fintype.card H * K := by
  apply exists_le_of_sum_le hS
  rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum]
  exact hB.suggestions_sum f G S hS D hD

end Suggestions

def projectionBudget (T : ℝ) (n : ℕ) := min (T^3200) (n : ℝ) * T^(-(9 : ℝ)/1000)

def projectionCap (C : Type) [Fintype C] :=
  (Fintype.card C : ℝ)^((1 : ℝ) - 4*projectionGamma)

/-- The native trace-pencil estimate supplies the projection hypothesis
for every nonzero scalar at once. -/
theorem exists_projection (K F : Type) [Field K] [DecidableEq K]
    [Field F] [Fintype F] [Algebra K F] {d m : ℕ}
    (hd : d = m * Module.finrank K F) (hm : 2 ≤ m) :
    ∃ B : F → Matrix (Fin d) (Fin d) K, (∀ z, (B z).IsSymm) ∧
      ∀ (T : ℝ), 0 ≤ T → T^3200 = (Fintype.card F : ℝ)^m →
        2 + 2*(m : ℝ)^2 ≤ (Fintype.card F : ℝ)^(2*projectionGamma) →
      ∀ (t : K), t ≠ 0 →
        Projection (fun c y ↦ t⁻¹ • (B c *ᵥ y)) (projectionBudget T) (projectionCap F) := by
  obtain ⟨B,hsym,hB⟩ := TracePencil.exists_symmetric_projection K F hd hm
  refine ⟨B,hsym,?_⟩
  intro T hT he hsize t ht f S hS D hD
  have hF : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hh := (div_le_iff₀ (mul_pos hF hpos)).mp (hB T hT he hsize f t ht S hS D hD)
  refine hh.trans_eq ?_
  rw [projectionCap, sub_eq_add_neg, Real.rpow_add hF, Real.rpow_one]
  ring

end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.Projection.small_suggestions
#print axioms ExplicitRIP.LineLists.exists_projection

