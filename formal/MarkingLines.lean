import MarkingDelete

/-!
# One mark per point for weighted lines

If every point lies on at least two occupied lines, then the points on
any fixed occupied line inject into the family of occupied lines. The
resulting bound on each occupancy contradicts the total cost bound.
-/

open Finset

namespace ExplicitRIP.Marking
noncomputable section

variable {X ι : Type}
variable (S : Finset X) (L : Finset ι) (inc : ι → X → Prop) [∀ i, DecidablePred (inc i)]

/-- Choose a second line through each point of the fixed line. Two
different points cannot choose the same line. -/
private lemma line_count (H : Finset ι) (hH : H ⊆ L)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (S.filter (fun x ↦ inc i x ∧ inc j x)).card ≤ 1)
    (hdeg : ∀ x ∈ S, 2 ≤ (H.filter (fun i ↦ inc i x)).card) (i : ι) (hi : i ∈ H) :
    (S.filter (inc i)).card ≤ H.card := by
  let A := S.filter (inc i)
  have hex (x : A) : ∃ j ∈ H, inc j x ∧ j ≠ i := by
    have hd := hdeg x (mem_filter.mp x.2).1
    obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset ι).card < (H.filter (fun k ↦ inc k x)).card by
        rw [card_singleton]
        exact hd)
    exact ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2, fun e ↦ hj' (mem_singleton.mpr e)⟩
  choose f hf hinc hne using hex
  let g (x : A) : H := ⟨f x, hf x⟩
  have hinj : Function.Injective g := by
    intro x y h
    have he : f x = f y := congrArg (fun j : H ↦ (j : ι)) h
    have hx := mem_filter.mp x.2
    have hy := mem_filter.mp y.2
    apply Subtype.ext
    exact card_le_one.mp (hpair i (hH hi) (f x) (hH (hf x)) (hne x).symm) _
      (mem_filter.mpr ⟨hx.1, hx.2, hinc x⟩) _
      (mem_filter.mpr ⟨hy.1, hy.2, he.symm ▸ hinc y⟩)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

private lemma light_point (c : ι → ℝ) {t : ℝ} (hS : S.Nonempty)
    (hc : ∀ i ∈ L, 0 ≤ c i) (hsum : ∑ i ∈ L, c i < t)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (S.filter (fun x ↦ inc i x ∧ inc j x)).card ≤ 1) :
    let H := L.filter (fun i ↦ t ≤ c i * (S.filter (inc i)).card)
    ∃ x ∈ S, (H.filter (fun i ↦ inc i x)).card < 2 := by
  intro H
  by_contra! hdeg
  have hH : H ⊆ L := filter_subset _ _
  have hn : 0 < (H.card : ℝ) := by
    obtain ⟨x, hx⟩ := hS
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
      ((hdeg x hx).trans (card_filter_le _ _)))
  have hle : ∑ _i ∈ H, t ≤ ∑ i ∈ H, c i * (H.card : ℝ) := by
    refine sum_le_sum fun i hi ↦ ?_
    have h := line_count S L inc H hH hpair hdeg i hi
    exact (mem_filter.mp hi).2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (hc i (hH hi)))
  rw [sum_const, nsmul_eq_mul, ← sum_mul, mul_comm _ t] at hle
  have hlt : ∑ i ∈ H, c i < t :=
    (sum_le_sum_of_subset_of_nonneg hH (fun i hi _ ↦ hc i hi)).trans_lt hsum
  exact hlt.not_ge (le_of_mul_le_mul_right hle hn)

/-- Every supported point is marked on at most one incident line.
A zero-weight line automatically satisfies the strict target. -/
theorem mark_lines [DecidableEq ι] (c : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (hc : ∀ i ∈ L, 0 ≤ c i) (hsum : ∑ i ∈ L, c i < t)
    (hpair : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → (S.filter (fun x ↦ inc i x ∧ inc j x)).card ≤ 1) :
    ∃ M : X → Finset ι, (∀ x, M x ⊆ L.filter (fun i ↦ inc i x) ∧ (M x).card ≤ 1) ∧
      (∀ x ∉ S, M x = ∅) ∧
      ∀ i ∈ L, c i * ((S.filter (fun x ↦ inc i x ∧ i ∉ M x)).card : ℝ) < t := by
  let good (i : ι) (n : ℕ) := c i * (n : ℝ) < t
  have hzero (i : ι) (_ : i ∈ L) : good i 0 := by simpa [good] using ht
  have hdown : ∀ i ∈ L, ∀ {m n : ℕ}, m ≤ n → good i n → good i m :=
    fun i hi _ _ h h' ↦ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (hc i hi)).trans_lt h'
  have h := mark_by_deletion S L (fun x ↦ L.filter (fun i ↦ inc i x))
    (fun i (_ : Unit) ↦ inc i) good (by decide : 0 < 2) hzero hdown
  have hlocal (T : Finset X) (hT : T ⊆ S) (hne : T.Nonempty) :
      ∃ x ∈ T, ∃ J ⊆ L.filter (fun i ↦ inc i x), J.card < 2 ∧
        ∀ i ∈ L, i ∉ J → ∀ _a : Unit, inc i x → good i (T.filter (inc i)).card := by
    have hpair' (i : ι) (hi : i ∈ L) (j : ι) (hj : j ∈ L) (hne : i ≠ j) :
        (T.filter (fun x ↦ inc i x ∧ inc j x)).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hT)).trans (hpair i hi j hj hne)
    let H := L.filter (fun i ↦ t ≤ c i * (T.filter (inc i)).card)
    obtain ⟨x, hx, hdeg⟩ := light_point T L inc c hne hc hsum hpair'
    refine ⟨x, hx, H.filter (fun i ↦ inc i x),
      filter_subset_filter _ (filter_subset _ _), hdeg, ?_⟩
    intro i hi hmiss _ hix
    apply lt_of_not_ge
    exact fun hlarge ↦ hmiss (mem_filter.mpr ⟨mem_filter.mpr ⟨hi, hlarge⟩, hix⟩)
  obtain ⟨M, hm, hout, hcount⟩ := h hlocal
  exact ⟨M, fun x ↦ ⟨(hm x).1, Nat.le_of_lt_succ (hm x).2⟩, hout, fun i hi ↦ hcount i hi ()⟩

end
end ExplicitRIP.Marking

#print axioms ExplicitRIP.Marking.mark_lines
