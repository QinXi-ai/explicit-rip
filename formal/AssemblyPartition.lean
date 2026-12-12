import AssemblyTensor

/-! # Direct sums over labels and rectangular masks -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section


variable {α β X Y W : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq W]

def MaskRect (l : α → X) (r : β → Y) (N : α → β → Prop) : Prop :=
  ∀ x y, ∃ P : α → Prop, ∃ Q : β → Prop,
    ∀ a b, l a = x → r b = y → (N a b ↔ P a ∧ Q b)

omit [DecidableEq X] [DecidableEq Y] in
lemma MaskRect.and {l : α → X} {r : β → Y} {N M : α → β → Prop}
    (hn : MaskRect l r N) (hm : MaskRect l r M) :
    MaskRect l r (fun a b ↦ N a b ∧ M a b) := by
  intro x y
  obtain ⟨p,q,h⟩ := hn x y
  obtain ⟨s,t,g⟩ := hm x y
  refine ⟨(fun a ↦ p a ∧ s a),(fun b ↦ q b ∧ t b),fun a b ha hb ↦ ?_⟩
  simp only [h a b ha hb,g a b ha hb]
  tauto

omit [DecidableEq X] [DecidableEq Y] in
lemma MaskRect.constant {l : α → X} {r : β → Y} (P : α → Prop) (Q : β → Prop) :
    MaskRect l r (fun a b ↦ P a ∧ Q b) := fun _ _ ↦ ⟨P,Q,fun _ _ _ _ ↦ Iff.rfl⟩

/-- First split by colors without assuming that the two color fibers
have the same size. -/
lemma split_colors [Fintype X] [Fintype Y] (l : α → X) (r : β → Y)
    (A : Finset α) (B : Finset β) (f : α → β → ℂ) :
    (∑ a ∈ A, ∑ b ∈ B, f a b) =
      ∑ x, ∑ y, ∑ a ∈ A with l a = x, ∑ b ∈ B with r b = y, f a b := by
  rw [← sum_fiberwise A l (fun a ↦ ∑ b ∈ B, f a b)]
  refine sum_congr rfl fun x _ ↦ ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ (sum_fiberwise B r (f a)).symm

def piece (A : Finset α) (l : α → W) (P : α → Prop) (w : W) :=
  A.filter fun a ↦ l a = w ∧ P a

@[simp] lemma mem_piece {A : Finset α} {l : α → W} {P : α → Prop} {w : W} {a : α} :
    a ∈ piece A l P w ↔ a ∈ A ∧ l a = w ∧ P a := mem_filter

lemma piece_sum (A : Finset α) (l : α → W) (P : α → Prop)
    (D : Finset W) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ w ∈ D, ∑ a ∈ piece A l P w, f a ≤ ∑ a ∈ A, f a := by
  calc
    _ ≤ ∑ w ∈ D, ∑ a ∈ A with l a = w, f a := by
      refine sum_le_sum fun w _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ ↦ hf a)
      intro a ha
      exact mem_filter.mpr ⟨(mem_piece.mp ha).1, (mem_piece.mp ha).2.1⟩
    _ ≤ _ := by
      rw [sum_fiberwise_eq_sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ ↦ hf a)

theorem split_pieces (A : Finset α) (B : Finset β) (l : α → W) (r : β → W)
    (P : α → Prop) (Q : β → Prop) (D : Finset W) (f : α → β → ℂ)
    (h : ∀ a ∈ A, ∀ b ∈ B, l a ≠ r b → f a b = 0) :
    (∑ a ∈ A, ∑ b ∈ B, if r b ∈ D ∧ P a ∧ Q b then f a b else 0) =
      ∑ w ∈ D, ∑ a ∈ piece A l P w, ∑ b ∈ piece B r Q w, f a b := by
  simp only [piece, sum_filter, ite_and, ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb ↦ ?_
  by_cases he : l a = r b
  · by_cases hp : P a <;> by_cases hq : Q b <;> simp [he,hp,hq]
  simp [h a ha b hb he]

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.split_colors
#print axioms ExplicitRIP.Assembly.piece_sum
#print axioms ExplicitRIP.Assembly.split_pieces
