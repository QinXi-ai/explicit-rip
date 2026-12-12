import ReferenceFieldElimination
import BinaryCost

/-! # Polynomial work per trial in the reference field search

The columns for squaring are obtained by shifting a basis word. Each shift
writes one vector directly. The first elimination tests the whole space.
The second tests the fixed-point equation on words with zero constant bit,
a complement of the unit. The order of trial words is unchanged.
-/

open Finset Function

namespace ExplicitRIP.RipSize.Algorithm.Binary.Reference

variable {n : ℕ}

private def high (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

/-- A shift with feedback from the high bit, one formula per output bit. -/
def advance (hn : 0 < n) (r a : Word n) : Word n := fun j ↦
  (if h : 0 < j.val then a ⟨j.val - 1, by omega⟩ else 0) + a (high hn) * r j

theorem advance_eq (hn : 0 < n) (r a : Word n) : advance hn r a = shift r a := by
  funext j
  have hterm (i : Fin n) :
      (a i • (if h : i.val + 1 < n then Pi.single (⟨i.val+1,h⟩ : Fin n) 1 else r)) j =
      (if i.val + 1 = j.val then a i else 0) +
      (if i = high hn then a i * r j else 0) := by
    rw [Pi.smul_apply, smul_eq_mul]
    split
    · rename_i hi
      simp [Pi.single_apply, Fin.ext_iff, high, show i.val ≠ n - 1 by omega,
        eq_comm (a := j.val)]
    · rename_i hi
      have he : i = high hn := Fin.ext (by unfold high; dsimp; omega)
      have hne : i.val + 1 ≠ j.val := by omega
      rw [ite_eq_right hne, ite_eq_left he, zero_add]
  rw [shift, Finset.sum_apply (M := fun _ : Fin n ↦ ZMod 2)]
  simp only [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, advance]
  congr 1
  split
  · rename_i hj
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hk : k.val + 1 = j.val := by unfold k; dsimp; omega
    rw [sum_eq_single k]
    · rw [ite_eq_left hk]
    · intro i _ hi
      exact ite_eq_right (fun h ↦ hi (Fin.ext (by omega)))
    · simp
  · rename_i hj
    exact (sum_eq_zero fun i _ ↦ ite_eq_right (by omega)).symm

def advanceColumn (hn : 0 < n) (r : Word n) (x : Column n) : Column n :=
  pack (advance hn r (unpack x))

lemma advanceColumn_iterate (hn : 0 < n) (r a : Word n) (k : ℕ) :
    (advanceColumn hn r)^[k] (pack a) = pack ((shift r)^[k] a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, advanceColumn, unpack_pack, advance_eq, iterate_succ_apply']

def squareColumn (hn : 0 < n) (r : Word n) (i : Fin n) : Column n :=
  (advanceColumn hn r)^[i.val] (pack (basis i))

theorem squareColumn_eq (hn : 0 < n) (r : Word n) (i : Fin n) :
    squareColumn hn r i = pack (square hn r (basis i)) := by
  rw [squareColumn, advanceColumn_iterate, square_apply, prod, sum_eq_single i]
  · simp [basis]
  · intro j _ hj
    rw [basis, Pi.single_eq_of_ne hj, zero_smul]
  · simp

def fixedColumn (hn : 0 < n) (r : Word n) (i : Fin n) : Column n :=
  pack (unpack (squareColumn hn r i) - basis i)

theorem fixedColumn_eq (hn : 0 < n) (r : Word n) (i : Fin n) :
    fixedColumn hn r i = pack ((square hn r - 1) (basis i)) := by
  rw [fixedColumn, squareColumn_eq, unpack_pack]
  rfl

def nonconstant (hn : 0 < n) : List (Fin n) :=
  (List.finRange n).filter (fun i ↦ decide (i ≠ ⟨0, hn⟩))

lemma nonconstant_nodup (hn : 0 < n) : (nonconstant hn).Nodup :=
  (List.nodup_finRange n).filter _

lemma supported_nonconstant (hn : 0 < n) (a : Word n) :
    Supported (nonconstant hn) a ↔ a ⟨0, hn⟩ = 0 := by
  simp [Supported, nonconstant]

lemma full_kernel_iff (f : Module.End (ZMod 2) (Word n)) :
    TrivialKernel (List.finRange n) f ↔ Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  simp [TrivialKernel, Supported]

lemma fixed_kernel_iff (hn : 0 < n) (r : Word n) :
    TrivialKernel (nonconstant hn) (square hn r - 1) ↔
      ∀ a, square hn r a = a → a = 0 ∨ a = unit hn := by
  constructor
  · intro h a ha
    let i : Fin n := ⟨0, hn⟩
    let f := square hn r - 1
    have hs : Supported (nonconstant hn) (a - a i • unit hn) := by
      rw [supported_nonconstant]
      simp [unit, i]
    have hu : f (unit hn) = 0 := by simp [f, square_apply, unit_prod]
    have he : f a = 0 := sub_eq_zero.mpr ha
    have he' : f (a - a i • unit hn) = 0 := by
      rw [map_sub, map_smul, he, hu, smul_zero, sub_self]
    have hz := sub_eq_zero.mp (h _ hs he')
    rcases bit_cases (a i) with h0 | h1
    · exact Or.inl (by simpa [h0] using hz)
    · exact Or.inr (by simpa [h1] using hz)
  · intro h a hs ha
    rcases h a (sub_eq_zero.mp ha) with h0 | h1
    · exact h0
    · rw [supported_nonconstant, h1] at hs
      simp [unit] at hs

/-- Two column eliminations, with no search over words in a single trial. -/
def fieldTest (hn : 0 < n) (r : Word n) : Bool :=
  independent (List.finRange n) (squareColumn hn r) &&
    independent (nonconstant hn) (fixedColumn hn r)

theorem fieldTest_iff (hn : 0 < n) (r : Word n) : fieldTest hn r = true ↔ Valid hn r := by
  rw [fieldTest, Bool.and_eq_true, funext (squareColumn_eq hn r), funext (fixedColumn_eq hn r),
    independent_iff _ (List.nodup_finRange n) (square hn r),
    independent_iff _ (nonconstant_nodup hn) (square hn r - 1),
    full_kernel_iff, fixed_kernel_iff, valid_iff_square]

/-- Run the original ordered search with the new trial predicate. -/
def selectReduction (hn : 0 < n) : Word n :=
  ((trials n).find? (fieldTest hn)).getD 0

theorem selectReduction_eq (hn : 0 < n) : selectReduction hn = reduction hn := by
  have h : fieldTest hn = fun r ↦ decide (Valid hn r) := by
    funext r
    exact Bool.eq_iff_iff.mpr ((fieldTest_iff hn r).trans decide_eq_true_iff.symm)
  rw [selectReduction, h, reduction]

theorem selectReduction_scan (hn : 0 < n) :
    let s := Cost.scan (fieldTest hn) (trials n)
    s.1.getD 0 = reduction hn ∧ s.2 ≤ 2^n := by
  obtain ⟨he, hc⟩ := Cost.scan_spec (fieldTest hn) (trials n)
  exact ⟨(congrArg (fun y ↦ y.getD 0) he).trans (selectReduction_eq hn),
    hc.trans_eq (trials_size n)⟩

end ExplicitRIP.RipSize.Algorithm.Binary.Reference

#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.advance_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.fieldTest_iff
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.selectReduction_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Binary.Reference.selectReduction_scan
