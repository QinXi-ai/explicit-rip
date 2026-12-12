import BoundedProgram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical words for the finite types of the frame search

Products use a mixed-radix code. Functions store one digit per
argument. Finite subsets use the bits of their indicator functions.
-/

open Finset

namespace ExplicitRIP.Bounded.FrameSearch

class Code (α : Type) where
  width : ℕ
  equiv : α ≃ Fin width

def size (α : Type) [Code α] : ℕ := Code.width α

def index {α : Type} [Code α] : α ≃ Fin (size α) := Code.equiv

def word {α : Type} [Code α] (a : α) := (index a).val

instance (n : ℕ) : Code (Fin n) := ⟨n,Equiv.refl _⟩
instance : Code Bool := ⟨2,finTwoEquiv.symm⟩

instance {α β : Type} [Code α] [Code β] : Code (α × β) :=
  ⟨size α * size β,(Equiv.prodCongr index index).trans finProdFinEquiv⟩

instance {α β : Type} [Code α] [Code β] : Code (α → β) :=
  ⟨size β ^ size α,(Equiv.arrowCongr index index).trans finFunctionFinEquiv⟩

def indicator {α : Type} [Fintype α] [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun S a := decide (a ∈ S)
  invFun b := univ.filter fun a ↦ b a = true
  left_inv S := by ext; simp
  right_inv b := by funext a; simp

instance {α : Type} [Fintype α] [DecidableEq α] [Code α] : Code (Finset α) :=
  ⟨size (α → Bool),indicator.trans index⟩

theorem size_eq (α : Type) [Code α] [Fintype α] : size α = Fintype.card α := by
  rw [Fintype.card_congr (index (α:=α)),Fintype.card_fin]

noncomputable def pick {α : Type} [Code α] (p : α → Prop) (h : ∃ a, p a) : α := by
  classical
  let S := univ.filter (fun k : Fin (size α) ↦ p (index.symm k))
  have hn : S.Nonempty := by
    obtain ⟨a,ha⟩ := h
    exact ⟨index a,by simp [S,ha]⟩
  exact index.symm (S.min' hn)

theorem pick_spec {α : Type} [Code α] (p : α → Prop) (h : ∃ a, p a) :
    p (pick p h) ∧ ∀ a, p a → word (pick p h) ≤ word a := by
  classical
  let S := univ.filter (fun k : Fin (size α) ↦ p (index.symm k))
  have hn : S.Nonempty := by
    obtain ⟨a,ha⟩ := h
    exact ⟨index a,by simp [S,ha]⟩
  change p (index.symm (S.min' hn)) ∧ ∀ a, p a → word (index.symm (S.min' hn)) ≤ word a
  refine ⟨(mem_filter.mp (S.min'_mem hn)).2,fun a ha ↦ ?_⟩
  rw [word,Equiv.apply_symm_apply]
  exact S.min'_le _ (by simp [S,ha])

theorem pick_iff {α : Type} [Code α] (p : α → Prop) (h : ∃ a, p a) (a : α) :
    a = pick p h ↔ p a ∧ ∀ b, p b → word a ≤ word b := by
  constructor
  · rintro rfl
    exact pick_spec p h
  · rintro ⟨ha,hm⟩
    have hs := pick_spec p h
    exact index.injective (Fin.ext (le_antisymm (hm _ hs.1) (hs.2 a ha)))

variable {I J : Type} {x : I → ℕ} {y : J → ℕ} {A B : I → Type}
  [∀ i, Code (A i)] [∀ i, Code (B i)]

def W (x : I → ℕ) {A : I → Type} [∀ i, Code (A i)] (a : ∀ i, A i) :=
  PT x (fun i ↦ word (a i))

namespace W

theorem expr {a : ∀ i, A i} (ha : W x a) : PT x (fun i ↦ word (a i)) := ha

theorem pull {a : ∀ i, A i} (ha : W x a) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    W y (fun j ↦ a (r j)) := ha.expr.pull r hr

theorem equal {a b : ∀ i, A i} (ha : W x a) (hb : W x b) :
    PB x (fun i ↦ a i = b i) :=
  (ha.expr.eq hb.expr).congr fun i ↦ by simp [word,← Fin.ext_iff]

theorem val {n : I → ℕ} {a : ∀ i, Fin (n i)} (ha : W x a) :
    PT x (fun i ↦ (a i).val) := ha

theorem fin {n : I → ℕ} {a : ∀ i, Fin (n i)} (ha : PT x (fun i ↦ (a i).val)) :
    W x a := ha

theorem bit {a : I → Bool} (ha : W x a) : PB x (fun i ↦ a i = true) := by
  refine PB.of_iff ha.expr fun i ↦ ?_
  cases a i <;> decide

theorem mk {a : ∀ i, A i} {b : ∀ i, B i} (ha : W x a) (hb : W x b)
    (hn : PT x (fun i ↦ size (B i))) :
    W x (fun i ↦ (a i,b i)) := hb.expr.add (hn.mul ha.expr)

theorem fst {v : ∀ i, A i × B i} (hv : W x v) (hn : PT x (fun i ↦ size (B i))) :
    W x (fun i ↦ (v i).1) := by
  refine (hv.expr.div hn).congr fun i ↦ ?_
  have h := Nat.add_mul_div_left (word (v i).2) (word (v i).1)
    (Nat.zero_lt_of_lt (index (v i).2).isLt)
  rw [Nat.div_eq_of_lt (show word (v i).2 < size (B i) from (index (v i).2).isLt),zero_add] at h
  exact h

theorem snd {v : ∀ i, A i × B i} (hv : W x v) (hn : PT x (fun i ↦ size (B i))) :
    W x (fun i ↦ (v i).2) := by
  refine (hv.expr.mod hn).congr fun i ↦ ?_
  change (word (v i).2 + size (B i) * word (v i).1) % size (B i) = word (v i).2
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (index (v i).2).isLt

theorem memBits [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {S : ∀ i, Finset (A i)}
    (hS : W x S) : W x (fun i ↦ indicator (S i)) := hS

end W
end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.pick_iff
