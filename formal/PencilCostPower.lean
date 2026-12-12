import PencilCostEmbedding
import PencilAlgorithmTrace

/-! # Relative power and trace computations with materialized products -/

open Finset ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {X : Listing K} {Y : Listing F} (R : Arithmetic Y) {n : ℕ}

def evaluate (X : Listing K) (a : F) (v : Fin n → K) :=
  let h := table X Y (algebraMap K F)
  R.total fun i ↦ R.times.read (h.read (v i),R.power a i.val)

@[simp] theorem evaluate_eq (X : Listing K) (a : F) (v : Fin n → K) :
    R.evaluate X a v = value a v := by
  simp only [evaluate,total_eq,times_eq,read_table,power_eq,value,Algebra.smul_def]

variable [Fintype K] [DecidableEq K] [Fintype F] [DecidableEq F]

def origin (X : Listing K) (n : ℕ) : F :=
  Y.pick fun a ↦
    (∀ x y : Fin n → K, R.evaluate X a x = R.evaluate X a y → x = y) ∧
    ∀ z : F, ∃ x : Fin n → K, R.evaluate X a x = z

theorem origin_eq (X : Listing K) (n : ℕ) : R.origin X n = generator K n Y := by
  refine pick_congr Y fun a ↦ ?_
  simp only [Generates,evaluate_eq]

def coefficients (X : Listing K) (n : ℕ) (a z : F) :=
  (X.words n).pick fun v ↦ R.evaluate X a v = z

omit [Fintype K] [DecidableEq K] [Fintype F] in
@[simp] theorem coefficients_eq (X : Listing K) (n : ℕ) (a z : F) :
    R.coefficients X n a z = expand X n a z :=
  pick_congr _ (fun _ ↦ by rw [evaluate_eq])

def trace (K : Type) [Fintype K] (n : ℕ) (x : F) :=
  R.total fun i : Fin n ↦ R.power x (Fintype.card K ^ i.val)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem trace_eq (K : Type) [Fintype K] (n : ℕ) (x : F) :
    R.trace K n x = traceSum K n x := by
  simp only [trace,total_eq,power_eq,traceSum,sum_range]

def dualValue (K : Type) [Fintype K] (a : F) (i : Fin n) :=
  Y.pick fun x ↦ ∀ j : Fin n, R.trace K n (R.times.read (x,R.power a j.val)) =
    if j = i then 1 else 0

omit [Fintype F] in
@[simp] theorem dualValue_eq (K : Type) [Fintype K] (a : F) (i : Fin n) :
    R.dualValue K a i = dual K Y a i := by
  refine pick_congr Y fun x ↦ ?_
  simp only [trace_eq,times_eq,power_eq]

end ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.evaluate_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.origin_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.coefficients_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.trace_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.Arithmetic.dualValue_eq
