import PencilCostCache

/-! # Materialized field operations for finite searches -/

open Finset ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {F : Type} [Field F] {X : Listing F} {n : ℕ}

/-- Store exactly two tables of pairs, normalized to integer codes. -/
structure Arithmetic (X : Listing F) where
  plus : Table (pairs X X) X
  times : Table (pairs X X) X
  plus_eq : ∀ a b, plus.read (a,b) = a+b
  times_eq : ∀ a b, times.read (a,b) = a*b

namespace Arithmetic

def build (X : Listing F) : Arithmetic X :=
  ⟨binaryTable X (· + ·), binaryTable X (· * ·), read_binaryTable _ _, read_binaryTable _ _⟩

theorem size [Fintype F] (R : Arithmetic X) :
    R.plus.codes.toArray.size + R.times.codes.toArray.size = 2 * (Fintype.card F)^2 := by
  have h : (pairs X X).size = (Fintype.card F)^2 := by
    rw [← Fintype.card_fin (pairs X X).size,← Fintype.card_congr (pairs X X).index,
      Fintype.card_prod,sq]
  rw [R.plus.codes.size_toArray,R.times.codes.size_toArray,h,two_mul]

/-- Store the running product as a normalized code after each step. -/
def power (R : Arithmetic X) (a : F) : ℕ → F
  | 0 => 1
  | k+1 => R.times.read (power R a k,a)

@[simp] theorem power_eq (R : Arithmetic X) (a : F) (k : ℕ) : R.power a k = a^k := by
  induction k with
  | zero => rw [power,pow_zero]
  | succ k ih => rw [power,R.times_eq,ih,pow_succ]

def total (R : Arithmetic X) (f : Fin n → F) : F :=
  ((List.finRange n).map f).foldr (fun a b ↦ R.plus.read (a,b)) 0

@[simp] theorem total_eq (R : Arithmetic X) (f : Fin n → F) :
    R.total f = ∑ i, f i := by
  have he : (List.finRange n).toFinset = univ := by ext; simp
  rw [← he,List.sum_toFinset f (List.nodup_finRange n), List.sum_eq_foldr,total]
  simp only [R.plus_eq]

def binaryValue (R : Arithmetic X) (a : F) (v : Fin n → ZMod 2) :=
  R.total fun i ↦ if v i = 0 then 0 else R.power a i.val

@[simp] theorem binaryValue_eq [Algebra (ZMod 2) F] (R : Arithmetic X) (a : F)
    (v : Fin n → ZMod 2) : R.binaryValue a v = value a v := by
  rw [binaryValue,R.total_eq,value]
  refine sum_congr rfl fun i _ ↦ ?_
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h (v i) with he | he <;> simp [he]

end Arithmetic

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.size
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.power_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.total_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.binaryValue_eq
