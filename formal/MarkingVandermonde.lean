import MarkingCosets
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The directions in the assembly argument

Blocks are indexed by Fin b, and κ indexes the coordinates inside each
block. Subtracting g times the second component from the first gives
odd powers of a, while the second component gives the even powers.
Interleaving them supplies all rows of the Vandermonde system.
-/

open Finset
open scoped Classical

namespace ExplicitRIP.Marking
noncomputable section

variable {F κ : Type} [Field F]

abbrev Blocks (b : ℕ) (κ F : Type) := Fin b → κ → F

/-- The vector (u, a²u, …, a^(2b-2)u) in b blocks. -/
def evenBlocks (b : ℕ) (a : F) (u : κ → F) : Blocks b κ F :=
  fun j k ↦ a^(2*j.val) * u k

/-- The parameterization of the direction indexed by a relative to g. -/
def directionMap (b : ℕ) (κ : Type) (g a : F) :
    (κ → F) →+ (Blocks b κ F × Blocks b κ F) where
  toFun u := ((a+g) • evenBlocks b a u, evenBlocks b a u)
  map_zero' := by ext <;> simp [evenBlocks]
  map_add' u v := by ext <;> simp [evenBlocks, mul_add]

lemma directionMap_apply (b : ℕ) (g a : F) (u : κ → F) :
    directionMap b κ g a u = ((a+g) • evenBlocks b a u, evenBlocks b a u) := rfl

/-- The additive subgroup L_{a,g}. -/
def slopeDirection (b : ℕ) (κ : Type) (g a : F) :
    AddSubgroup (Blocks b κ F × Blocks b κ F) :=
  (directionMap b κ g a).range

lemma mem_slopeDirection {b : ℕ} {g a : F} {x : Blocks b κ F × Blocks b κ F} :
    x ∈ slopeDirection b κ g a ↔
      ∃ u : κ → F, ((a+g) • evenBlocks b a u, evenBlocks b a u) = x :=
  AddMonoidHom.mem_range

lemma directionMap_injective {b : ℕ} (hb : 0 < b) (g a : F) :
    Function.Injective (directionMap b κ g a) := by
  intro u v he
  funext k
  have h := congrArg (fun z : Blocks b κ F × Blocks b κ F ↦ z.2 ⟨0,hb⟩ k) he
  simpa [directionMap_apply, evenBlocks] using h

theorem slopeDirection_card [Fintype F] [Fintype κ] {b : ℕ} (hb : 0 < b) (g a : F) :
    Nat.card (slopeDirection b κ g a) = Fintype.card F ^ Fintype.card κ := by
  have he : Nat.card (slopeDirection b κ g a) = Nat.card (κ → F) :=
    (Nat.card_congr (Equiv.ofInjective (directionMap b κ g a) (directionMap_injective hb g a))).symm
  rw [he, Nat.card_eq_fintype_card, Fintype.card_fun]

private lemma vandermonde_zero {n : ℕ} {a : Fin n → F} (ha : Function.Injective a)
    (w : Fin n → F) (h : ∀ j : Fin n, ∑ i, w i * (a i)^j.val = 0) : w = 0 := by
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr ha
  have hunit : IsUnit (Matrix.vandermonde a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  apply Matrix.vecMul_injective_of_isUnit hunit
  change Matrix.vecMul w (Matrix.vandermonde a) = Matrix.vecMul 0 (Matrix.vandermonde a)
  rw [Matrix.zero_vecMul]
  funext j
  exact h j

private lemma interleave {b : ℕ} (a : Fin (2*b) → F) (g : F)
    (u : Fin (2*b) → κ → F) (h : ∑ i, directionMap b κ g (a i) (u i) = 0)
    (k : κ) (t : Fin (2*b)) :
    ∑ i, u i k * (a i)^t.val = 0 := by
  have heven (j : Fin b) : ∑ i, (a i)^(2*j.val) * u i k = 0 := by
    have he := congrArg (fun z : Blocks b κ F × Blocks b κ F ↦ z.2 j k) h
    change (∑ i, directionMap b κ g (a i) (u i)).2 j k = 0 at he
    rw [Prod.snd_sum, Finset.sum_apply j, Finset.sum_apply k] at he
    exact he
  have hfst (j : Fin b) : ∑ i, (a i + g) * ((a i)^(2*j.val) * u i k) = 0 := by
    have he := congrArg (fun z : Blocks b κ F × Blocks b κ F ↦ z.1 j k) h
    change (∑ i, directionMap b κ g (a i) (u i)).1 j k = 0 at he
    rw [Prod.fst_sum, Finset.sum_apply j, Finset.sum_apply k] at he
    exact he
  have hodd (j : Fin b) : ∑ i, (a i)^(2*j.val+1) * u i k = 0 := by
    calc
      _ = ∑ i, ((a i + g) * ((a i)^(2*j.val) * u i k) -
          g * ((a i)^(2*j.val) * u i k)) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ]
        ring
      _ = 0 := by rw [sum_sub_distrib, ← mul_sum, heven, hfst, mul_zero, sub_zero]
  let j : Fin b := ⟨t.val / 2, by omega⟩
  have hj : t.val = 2*j.val ∨ t.val = 2*j.val + 1 := by
    change t.val = 2*(t.val / 2) ∨ t.val = 2*(t.val / 2) + 1
    omega
  simp_rw [mul_comm (u _ k)]
  rcases hj with he | ho
  · rw [he]
    exact heven j
  · rw [ho]
    exact hodd j

/-- Any 2b distinct scalar labels give a direct sum, for any choice
of eligible labels D and any block width. -/
theorem slopeDirection_independent (b : ℕ) (κ : Type) (g : F) (D : Finset F) :
    IndependentDirections D (slopeDirection b κ g) (2*b) := by
  intro a ha _ v hv hsum
  have hex (i : Fin (2*b)) : ∃ u, directionMap b κ g (a i) u = v i :=
    AddMonoidHom.mem_range.mp (hv i)
  choose u hu using hex
  have h : ∑ i, directionMap b κ g (a i) (u i) = 0 := by simpa only [hu] using hsum
  intro i
  have hz : u i = 0 := by
    funext k
    exact congrFun (vandermonde_zero ha (fun j ↦ u j k) (interleave a g u h k)) i
  rw [← hu, hz, map_zero]

/-- The concrete marking conclusion with Q equal to the field order. -/
theorem mark_vandermonde [Fintype F] [DecidableEq F] {b R : ℕ}
    (S : Finset (Blocks b κ F × Blocks b κ F)) (D : Finset F) (g : F)
    (hb : 0 < b) (hR : 0 < R) (hsmall : S.card * Fintype.card F^(2*b) < R^(2*b)) :
    ∃ M : (Blocks b κ F × Blocks b κ F) → Finset F,
      (∀ x, M x ⊆ D ∧ (M x).card < 2*b) ∧ (∀ x ∉ S, M x = ∅) ∧
      ∀ a ∈ D, ∀ y, (S.filter (fun x ↦ x-y ∈ slopeDirection b κ g a ∧ a ∉ M x)).card < R :=
  mark_cosets S D (slopeDirection b κ g) (by positivity) hR (card_le_univ D) hsmall
    (slopeDirection_independent b κ g D)

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.slopeDirection_card
#print axioms ExplicitRIP.Marking.slopeDirection_independent
#print axioms ExplicitRIP.Marking.mark_vandermonde
