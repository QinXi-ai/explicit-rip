import RipAlgorithmField
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Field recognition by squaring on binary words

For every reduction word, left multiplication is a polynomial in the shift.
The unit vector is cyclic for the shift, so all the ring laws hold even for
reducible candidates. Injectivity of squaring and absence of nontrivial
idempotents then characterize the fields among these finite rings.
-/

open Finset Function

namespace ExplicitRIP.RipSize.Algorithm.Binary.Reference

variable {n : ℕ}

lemma bit_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private def step (r : Word n) : Module.End (ZMod 2) (Word n) where
  toFun := shift r
  map_add' a b := by
    simp only [shift, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c a := by
    simp only [shift, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

private def left (r a : Word n) : Module.End (ZMod 2) (Word n) :=
  ∑ i, a i • (step r ^ i.val)

private lemma left_apply (r a b : Word n) : left r a b = prod r a b := by
  simp only [left, LinearMap.sum_apply, LinearMap.smul_apply, pow_apply_eq_iterate, prod]
  rfl

private lemma left_shift (r a : Word n) : Function.Commute (left r a) (shift r) := by
  intro b
  rw [left_apply, left_apply]
  change prod r a (shift r b) = step r (prod r a b)
  rw [prod, prod, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ← iterate_succ_apply, iterate_succ_apply']
  rfl

lemma prod_left_comm (r a b c : Word n) :
    prod r a (prod r b c) = prod r b (prod r a c) := by
  rw [← left_apply r a, ← left_apply r a, prod, prod, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, (left_shift r a).iterate_right i.val c]

lemma unit_prod (hn : 0 < n) (r a : Word n) : prod r (unit hn) a = a := by
  rw [prod, unit, sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_smul]
  · simp

private lemma cyclic (hn : 0 < n) (r : Word n) (i : Fin n) :
    (shift r)^[i.val] (unit hn) = Pi.single i 1 := by
  obtain ⟨i, hi⟩ := i
  change (shift r)^[i] (unit hn) = Pi.single (⟨i, hi⟩ : Fin n) 1
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < n := by omega
    rw [iterate_succ_apply', ih hi', shift, sum_eq_single (⟨i, hi'⟩ : Fin n)]
    · rw [Pi.single_eq_same, one_smul, dite_eq_left hi]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · simp

lemma prod_unit (hn : 0 < n) (r a : Word n) : prod r a (unit hn) = a := by
  funext j
  rw [prod, Finset.sum_apply (M := fun _ : Fin n ↦ ZMod 2), sum_eq_single j]
  · rw [cyclic, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro i _ hi
    rw [cyclic, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  · simp

lemma prod_comm (hn : 0 < n) (r a b : Word n) : prod r a b = prod r b a := by
  simpa only [prod_unit hn] using prod_left_comm r a b (unit hn)

lemma prod_assoc (hn : 0 < n) (r a b c : Word n) :
    prod r (prod r a b) c = prod r a (prod r b c) := by
  rw [prod_comm hn r _ c, prod_left_comm, prod_comm hn r c b]

lemma prod_add (r a b c : Word n) : prod r a (b + c) = prod r a b + prod r a c := by
  simpa only [left_apply] using map_add (left r a) b c

lemma add_prod (r a b c : Word n) : prod r (a + b) c = prod r a c + prod r b c := by
  simp only [prod, Pi.add_apply, add_smul, sum_add_distrib]

lemma zero_prod (r a : Word n) : prod r 0 a = 0 := by
  simp [prod]

lemma prod_zero (r a : Word n) : prod r a 0 = 0 := by
  simpa only [left_apply] using map_zero (left r a)

/-- Frobenius is linear over the two-element base field. -/
def square (hn : 0 < n) (r : Word n) : Module.End (ZMod 2) (Word n) where
  toFun a := prod r a a
  map_add' a b := by
    have hcancel (v : Word n) : v + v = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
    rw [prod_add, add_prod, add_prod, prod_comm hn r b a, ← add_assoc,
      add_assoc (prod r a a), hcancel, add_zero]
  map_smul' c a := by
    rcases bit_cases c with rfl | rfl <;> simp [zero_prod]

lemma square_apply (hn : 0 < n) (r a : Word n) : square hn r a = prod r a a := rfl

private lemma iterate_factor (hn : 0 < n) (r a : Word n) (k : ℕ) :
    ∃ y, (square hn r)^[k+1] a = prod r (prod r a a) y := by
  induction k with
  | zero => exact ⟨unit hn, (prod_unit hn r _).symm⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨prod r y ((square hn r)^[k+1] a), ?_⟩
    rw [iterate_succ_apply', square_apply, ← prod_assoc hn, ← hy]

/-- A positive return time for squaring gives a²y = a. Then ay is a
nonzero idempotent and must be the unit. -/
theorem exists_inverse (hn : 0 < n) (r : Word n) (hinj : Injective (square hn r))
    (hfix : ∀ x, square hn r x = x → x = 0 ∨ x = unit hn)
    (a : Word n) (ha : a ≠ 0) : ∃ y, prod r a y = unit hn := by
  obtain ⟨k, hk, hperiod⟩ := mem_periodicPts.mp (hinj.mem_periodicPts a)
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y, hy⟩ := iterate_factor hn r a k
    have h : prod r a (prod r a y) = a :=
      (prod_assoc hn r a a y).symm.trans (hy.symm.trans hperiod)
    have idem : square hn r (prod r a y) = prod r a y := by
      rw [square_apply, prod_assoc hn, prod_comm hn r y, ← prod_assoc hn, h]
    refine ⟨y, (hfix _ idem).resolve_left ?_⟩
    intro he
    rw [he, prod_zero] at h
    exact ha h.symm

theorem valid_iff_square (hn : 0 < n) (r : Word n) :
    Valid hn r ↔ Injective (square hn r) ∧
      ∀ a, square hn r a = a → a = 0 ∨ a = unit hn := by
  constructor
  · intro h
    have hzero := h.2.2.2.2.2
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      exact (hzero a a ha).elim id id
    · intro a ha
      have he : prod r a (a - unit hn) = 0 := by
        rw [← left_apply, map_sub, left_apply, left_apply, prod_unit, ← square_apply hn, ha, sub_self]
      exact (hzero _ _ he).imp_right sub_eq_zero.mp
  · rintro ⟨hinj, hfix⟩
    refine ⟨prod_assoc hn r, prod_comm hn r, unit_prod hn r, prod_add r, zero_prod r, ?_⟩
    intro a b hab
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨y, hy⟩ := exists_inverse hn r hinj hfix a ha
    right
    calc
      b = prod r (unit hn) b := (unit_prod hn r b).symm
      _ = prod r (prod r a y) b := by rw [hy]
      _ = 0 := by rw [prod_comm hn r a y, prod_assoc hn, hab, prod_zero]

end ExplicitRIP.RipSize.Algorithm.Binary.Reference

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.valid_iff_square
