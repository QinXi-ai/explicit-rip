import MarkingDelete

/-!
# Counting walks with distinct directions

A walk has R choices at each step, including the possibility of staying at
the current point. Directions are chosen deterministically from the
previous history. A walk can be recovered from its endpoint and ordered
directions because the displacements in those directions sum directly.
-/

open Finset
open scoped Classical

namespace ExplicitRIP.Marking
noncomputable section

variable {V ι : Type} [AddCommGroup V]

/-- Directness is required only on h distinct members of D. -/
def IndependentDirections (D : Finset ι) (U : ι → AddSubgroup V) (h : ℕ) : Prop :=
  ∀ d : Fin h → ι, Function.Injective d → (∀ j, d j ∈ D) →
    ∀ v : Fin h → V, (∀ j, v j ∈ U (d j)) → ∑ j, v j = 0 → ∀ j, v j = 0

lemma IndependentDirections.mono {D D' : Finset ι} {U : ι → AddSubgroup V} {h : ℕ}
    (hdir : IndependentDirections D U h) (hle : D' ⊆ D) : IndependentDirections D' U h :=
  fun d hinj hd ↦ hdir d hinj (fun j ↦ hle (hd j))

/-- Points of S on the translate x + U. -/
def cosetPoints (S : Finset V) (U : AddSubgroup V) (x : V) :=
  S.filter (fun y ↦ y-x ∈ U)

@[simp] lemma mem_cosetPoints {S : Finset V} {U : AddSubgroup V} {x y : V} :
    y ∈ cosetPoints S U x ↔ y ∈ S ∧ y-x ∈ U := mem_filter

/-- Directions whose current coset has at least R points. -/
def occupied (S : Finset V) (D : Finset ι) (U : ι → AddSubgroup V) (R : ℕ) (x : V) :=
  D.filter (fun i ↦ R ≤ (cosetPoints S (U i) x).card)

private structure Routes (S : Finset V) (D : Finset ι) (U : ι → AddSubgroup V)
    (x : V) (k R : ℕ) where
  dir : (Fin k → Fin R) → Fin k → ι
  move : (Fin k → Fin R) → Fin k → V
  eligible : ∀ a j, dir a j ∈ D
  distinct : ∀ a, Function.Injective (dir a)
  along : ∀ a j, move a j ∈ U (dir a j)
  stays : ∀ a, x + ∑ j, move a j ∈ S
  readable : Function.Injective move

/-- Extend all partial walks at once. We store the newest step first,
so that peeling off its head leaves the previously constructed walk. -/
private lemma build_routes (S : Finset V) (D : Finset ι) (U : ι → AddSubgroup V)
    {x : V} (hx : x ∈ S) {h R : ℕ} (hmin : ∀ y ∈ S, h ≤ (occupied S D U R y).card)
    (k : ℕ) (hk : k ≤ h) : Nonempty (Routes S D U x k R) := by
  induction k with
  | zero =>
    exact ⟨{
      dir := fun _ ↦ Fin.elim0
      move := fun _ ↦ Fin.elim0
      eligible := fun _ j ↦ Fin.elim0 j
      distinct := fun _ j ↦ Fin.elim0 j
      along := fun _ j ↦ Fin.elim0 j
      stays := by simpa using hx
      readable := fun _ _ _ ↦ Subsingleton.elim _ _ }⟩
  | succ k ih =>
    obtain ⟨p⟩ := ih (by omega)
    let v (a : Fin k → Fin R) := x + ∑ j, p.move a j
    have hex (a : Fin k → Fin R) :
        ∃ i ∈ D, i ∉ Set.range (p.dir a) ∧ R ≤ (cosetPoints S (U i) (v a)).card := by
      have hu : (univ.image (p.dir a)).card ≤ k := by
        simpa only [card_univ, Fintype.card_fin] using (card_image_le (s := univ) (f := p.dir a))
      have hocc := hmin (v a) (p.stays a)
      obtain ⟨i, hi, hnew⟩ := exists_mem_notMem_of_card_lt_card
        (show (univ.image (p.dir a)).card < (occupied S D U R (v a)).card by omega)
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      exact ⟨i, hi, fun ⟨j, hj⟩ ↦ hnew (mem_image.mpr ⟨j, mem_univ _, hj⟩), hi'⟩
    choose d hd hnew hsize using hex
    let next (a : Fin k → Fin R) : Fin R ↪ ↥(cosetPoints S (U (d a)) (v a)) :=
      Classical.choice (Function.Embedding.nonempty_of_card_le
        (by rw [Fintype.card_fin, Fintype.card_coe]; exact hsize a))
    let pre (a : Fin (k+1) → Fin R) : Fin k → Fin R := Fin.tail a
    let w (a : Fin (k+1) → Fin R) : V := next (pre a) (a 0)
    have hw (a : Fin (k+1) → Fin R) : w a ∈ S ∧ w a - v (pre a) ∈ U (d (pre a)) :=
      mem_cosetPoints.mp (next (pre a) (a 0)).2
    refine ⟨{
      dir := fun a ↦ Fin.cons (d (pre a)) (p.dir (pre a))
      move := fun a ↦ Fin.cons (w a - v (pre a)) (p.move (pre a))
      eligible := ?_
      distinct := ?_
      along := ?_
      stays := ?_
      readable := ?_ }⟩
    · intro a
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨hd _, p.eligible _⟩
    · intro a
      exact Fin.cons_injective_iff.mpr ⟨hnew _, p.distinct _⟩
    · intro a
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨(hw a).2, p.along _⟩
    · intro a
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [add_comm (w a - v (pre a)), ← add_assoc]
      change v (pre a) + (w a - v (pre a)) ∈ S
      rw [add_sub_cancel]
      exact (hw a).1
    · intro a b he
      obtain ⟨hhead, htail⟩ := Fin.cons_inj.mp he
      have hp : pre a = pre b := p.readable htail
      rw [hp] at hhead
      have hw' : w a = w b := sub_left_inj.mp hhead
      unfold w at hw'
      rw [hp] at hw'
      have h0 : a 0 = b 0 := (next (pre b)).injective (Subtype.ext hw')
      exact (Fin.cons_self_tail a).symm.trans
        ((Fin.cons_inj.mpr ⟨h0, hp⟩).trans (Fin.cons_self_tail b))

/-- Deterministic choices of the directions and R choices of a neighbor
give R^h walks, and each endpoint and direction sequence occurs at most
once. -/
theorem walk_count (S : Finset V) (D : Finset ι) (U : ι → AddSubgroup V)
    {h R : ℕ} (hS : S.Nonempty) (hdir : IndependentDirections D U h)
    (hmin : ∀ y ∈ S, h ≤ (occupied S D U R y).card) :
    R^h ≤ S.card * D.card^h := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨p⟩ := build_routes S D U hx hmin h le_rfl
  let f (a : Fin h → Fin R) : S × (Fin h → D) :=
    (⟨x + ∑ j, p.move a j, p.stays a⟩, fun j ↦ ⟨p.dir a j, p.eligible a j⟩)
  have hinj : Function.Injective f := by
    intro a b he
    have hd (j : Fin h) : p.dir a j = p.dir b j :=
      congrArg (fun y : S × (Fin h → D) ↦ (y.2 j : ι)) he
    have hs : x + ∑ j, p.move a j = x + ∑ j, p.move b j :=
      congrArg (fun y : S × (Fin h → D) ↦ (y.1 : V)) he
    have hz := hdir (p.dir a) (p.distinct a) (p.eligible a)
      (fun j ↦ p.move a j - p.move b j)
      (fun j ↦ (U _).sub_mem (p.along a j) (by rw [hd j]; exact p.along b j))
      (by rw [sum_sub_distrib, add_left_cancel hs, sub_self])
    exact p.readable (funext fun j ↦ sub_eq_zero.mp (hz j))
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_injective f hinj

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.walk_count
