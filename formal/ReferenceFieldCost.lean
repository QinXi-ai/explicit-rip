import ReferenceField

/-! # Counting coordinate writes and pivot tests

One charge is a write of one binary coordinate in a generated, shifted,
differenced or eliminated column, or one bit tested while finding a pivot.
The instrumented routines follow the short circuits of the field test and
the first-success search. The count concerns the predicates evaluated on the
trial list. It excludes generating that list and Lean runtime overhead.
-/

open Function

namespace ExplicitRIP.RipSize.Algorithm.Binary.Reference

variable {n : ℕ}

/-- Charge n writes for the basis vector and n for each new shifted vector. -/
def shiftedCost (hn : 0 < n) (r : Word n) (i : Fin n) : ℕ → Column n × ℕ
  | 0 => (pack (basis i), n)
  | k + 1 =>
    let t := shiftedCost hn r i k
    (advanceColumn hn r t.1, t.2 + n)

theorem shiftedCost_eq (hn : 0 < n) (r : Word n) (i : Fin n) (k : ℕ) :
    shiftedCost hn r i k = ((advanceColumn hn r)^[k] (pack (basis i)), (k + 1) * n) := by
  induction k with
  | zero => simp [shiftedCost]
  | succ k ih =>
    rw [shiftedCost, ih, iterate_succ_apply', Nat.succ_mul (k + 1)]

def squareCost (hn : 0 < n) (r : Word n) (i : Fin n) : Column n × ℕ :=
  shiftedCost hn r i i.val

def fixedCost (hn : 0 < n) (r : Word n) (i : Fin n) : Column n × ℕ :=
  let t := squareCost hn r i
  (pack (unpack t.1 - basis i), t.2 + n)

lemma squareCost_spec (hn : 0 < n) (r : Word n) (i : Fin n) :
    (squareCost hn r i).1 = squareColumn hn r i ∧ (squareCost hn r i).2 ≤ n * n := by
  rw [squareCost, shiftedCost_eq]
  exact ⟨rfl, Nat.mul_le_mul_right n i.isLt⟩

lemma fixedCost_spec (hn : 0 < n) (r : Word n) (i : Fin n) :
    (fixedCost hn r i).1 = fixedColumn hn r i ∧ (fixedCost hn r i).2 ≤ n * n + n := by
  obtain ⟨he, hc⟩ := squareCost_spec hn r i
  exact ⟨by simp only [fixedCost, he, fixedColumn], Nat.add_le_add_right hc n⟩

private def eliminateCost (p : Column n) (j : Fin n) (x : Column n × ℕ) : Column n × ℕ :=
  (pack (unpack x.1 - unpack x.1 j • unpack p), x.2 + n)

/-- A column is evaluated when it is selected as a prospective pivot.
Each earlier pivot adds a single vector update to that column's cost. -/
def independentCost : List (Fin n) → (Fin n → Column n × ℕ) → Bool × ℕ
  | [], _ => (true, 0)
  | i :: is, columns =>
    let p := columns i
    let t := Cost.scan (fun j ↦ decide (unpack p.1 j = 1)) (List.finRange n)
    match t.1 with
    | none => (false, p.2 + t.2)
    | some j =>
      let z := independentCost is (fun k ↦ eliminateCost p.1 j (columns k))
      (z.1, p.2 + t.2 + z.2)

theorem independentCost_spec (is : List (Fin n)) (columns : Fin n → Column n × ℕ)
    (B : ℕ) (hb : ∀ i, (columns i).2 ≤ B) :
    (independentCost is columns).1 = independent is (fun i ↦ (columns i).1) ∧
    (independentCost is columns).2 ≤ is.length * (B + is.length * n) := by
  induction is generalizing columns B with
  | nil => simp [independentCost, independent]
  | cons i is ih =>
    let test := fun j ↦ decide (unpack (columns i).1 j = 1)
    let t := Cost.scan test (List.finRange n)
    obtain ⟨he, hc⟩ := Cost.scan_spec test (List.finRange n)
    have htest : t.2 ≤ n := hc.trans_eq List.length_finRange
    have hfirst : (columns i).2 + t.2 ≤ B + (is.length + 1) * n := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (hb i) (htest.trans (Nat.le_add_left _ _))
    have hsize : (i :: is).length * (B + (i :: is).length * n) =
        B + (is.length + 1) * n + is.length * (B + n + is.length * n) := by
      rw [List.length_cons]
      ring
    simp only [independentCost, independent, hsize]
    rw [← he]
    cases ht : t.1 with
    | none => exact ⟨rfl, hfirst.trans (Nat.le_add_right _ _)⟩
    | some j =>
      obtain ⟨hr, hz⟩ := ih (fun k ↦ eliminateCost (columns i).1 j (columns k)) (B + n)
        (fun k ↦ Nat.add_le_add_right (hb k) n)
      exact ⟨hr, Nat.add_le_add hfirst hz⟩

lemma nonconstant_length_lt (hn : 0 < n) : (nonconstant hn).length < n := by
  by_contra! h
  have hs : (nonconstant hn).Sublist (List.finRange n) := List.filter_sublist
  have he := hs.eq_of_length_le (by simpa using h)
  have hz : (⟨0, hn⟩ : Fin n) ∈ nonconstant hn := by rw [he]; exact List.mem_finRange _
  simp [nonconstant] at hz

def fieldTestCost (hn : 0 < n) (r : Word n) : Bool × ℕ :=
  let s := independentCost (List.finRange n) (squareCost hn r)
  if s.1 then
    let t := independentCost (nonconstant hn) (fixedCost hn r)
    (t.1, s.2 + t.2)
  else (false, s.2)

theorem fieldTestCost_spec (hn : 0 < n) (r : Word n) :
    (fieldTestCost hn r).1 = fieldTest hn r ∧ (fieldTestCost hn r).2 ≤ 4 * n^3 := by
  obtain ⟨hs, hc⟩ := independentCost_spec (List.finRange n) (squareCost hn r)
    (n * n) (fun i ↦ (squareCost_spec hn r i).2)
  obtain ⟨ht, hd⟩ := independentCost_spec (nonconstant hn) (fixedCost hn r)
    (n * n + n) (fun i ↦ (fixedCost_spec hn r i).2)
  rw [funext (fun i ↦ (squareCost_spec hn r i).1)] at hs
  rw [funext (fun i ↦ (fixedCost_spec hn r i).1)] at ht
  rw [List.length_finRange] at hc
  have hl := nonconstant_length_lt hn
  have hb : n * n + n + (nonconstant hn).length * n ≤ n * n + n * n := by
    have h := Nat.mul_le_mul_right n hl
    rw [Nat.succ_mul] at h
    omega
  have hsum := Nat.add_le_add hc (hd.trans (Nat.mul_le_mul hl.le hb))
  rw [show n * (n * n + n * n) + n * (n * n + n * n) = 4 * n^3 by ring] at hsum
  simp only [fieldTestCost, fieldTest, hs, ht]
  split
  · rename_i h
    exact ⟨by simp [h], hsum⟩
  · rename_i h
    exact ⟨by simp [h], (Nat.le_add_right _ _).trans hsum⟩

def searchCost (hn : 0 < n) : List (Word n) → Option (Word n) × ℕ
  | [] => (none, 0)
  | r :: rs =>
    let z := fieldTestCost hn r
    if z.1 then (some r, z.2) else
      let t := searchCost hn rs
      (t.1, z.2 + t.2)

theorem searchCost_spec (hn : 0 < n) (rs : List (Word n)) :
    (searchCost hn rs).1 = rs.find? (fieldTest hn) ∧
    (searchCost hn rs).2 ≤ rs.length * (4 * n^3) := by
  induction rs with
  | nil => simp [searchCost]
  | cons r rs ih =>
    obtain ⟨he, hc⟩ := fieldTestCost_spec hn r
    simp only [searchCost, List.find?_cons, he, List.length_cons, Nat.succ_mul rs.length]
    rw [Nat.add_comm (rs.length * _)]
    cases fieldTest hn r with
    | false => exact ⟨ih.1, Nat.add_le_add hc ih.2⟩
    | true => exact ⟨rfl, hc.trans (Nat.le_add_right _ _)⟩

theorem reduction_cost (hn : 0 < n) :
    let s := searchCost hn (trials n)
    s.1.getD 0 = reduction hn ∧ s.2 ≤ 2^n * (4 * n^3) := by
  obtain ⟨he, hc⟩ := searchCost_spec hn (trials n)
  rw [trials_size] at hc
  exact ⟨(congrArg (fun y ↦ y.getD 0) he).trans (selectReduction_eq hn), hc⟩

end ExplicitRIP.RipSize.Algorithm.Binary.Reference

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.independentCost_spec
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.fieldTestCost_spec
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.reduction_cost
