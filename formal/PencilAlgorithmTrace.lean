import PencilAlgorithmSearch
import TracePencilMatrix

/-! # Trace duals and the Moore inverse by individual field-element searches -/

open Finset Module ExplicitRIP.TracePencil
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Pencils

variable {F L E : Type} [Field F] [Fintype F] [Field L] [Algebra F L] {m : ℕ}

/-- The trace is evaluated inside L, avoiding any inverse field embedding. -/
def traceSum (F : Type) [Fintype F] (m : ℕ) (x : L) :=
  ∑ i ∈ range m, x^(Fintype.card F ^ i)

theorem traceSum_eq [Finite L] (h : finrank F L = m) (x : L) :
    traceSum F m x = algebraMap F L (Algebra.trace F L x) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, h, ← Fintype.card_eq_nat_card]
  rfl

variable [DecidableEq L]

/-- A single element of the trace dual is characterized by m traces. -/
def dual (F : Type) [Fintype F] (Y : Listing L) (a : L) (i : Fin m) :=
  Y.pick fun x ↦ ∀ j : Fin m, traceSum F m (x * a^j.val) = if j = i then 1 else 0

theorem dual_eq [Finite L] (Y : Listing L) (a : L) (b : Basis (Fin m) F L)
    (hb : ∀ i : Fin m, b i = a^i.val) (i : Fin m) : dual F Y a i = b.traceDual i := by
  have hm : finrank F L = m := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have h (j : Fin m) :
      traceSum F m (b.traceDual i * a^j.val) = if j = i then 1 else 0 := by
    rw [← hb j,traceSum_eq hm,b.trace_traceDual_mul]
    split <;> simp
  refine Y.pick_eq _ h fun x hx ↦ ?_
  apply b.traceDual.equivFun.injective
  funext j
  rw [Basis.equivFun_apply,Basis.equivFun_apply,Basis.traceDual_repr_apply,
    Basis.traceDual_repr_apply,Algebra.traceForm_apply,Algebra.traceForm_apply,hb j]
  apply (algebraMap F L).injective
  rw [← traceSum_eq hm, ← traceSum_eq hm]
  exact (hx j).trans (h j).symm

variable [Field E] [Algebra L E]

/-- Use the transpose of the dual Moore matrix in place of matrix inversion. -/
def entry (F : Type) [Fintype F] (Y : Listing L) (a : L) (θ : E) (i j : Fin m) : E :=
  ∑ k : Fin m,
    (algebraMap L E (dual F Y a i))^(Fintype.card F ^ k.val) *
      (θ * algebraMap L E (dual F Y a j))^(Fintype.card F ^ k.val)

theorem entry_eq [Finite L] (Y : Listing L) (a : L) (b : Basis (Fin m) F L)
    (hb : ∀ i : Fin m, b i = a^i.val) (θ : E) (i j : Fin m) :
    entry F Y a θ i j = transfer b θ i j := by
  rw [transfer,moore_inv,Matrix.mul_apply]
  unfold entry
  refine sum_congr rfl fun k _ ↦ ?_
  rw [dual_eq Y a b hb,dual_eq Y a b hb,Matrix.transpose_apply,scaledDual_apply]
  rfl

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.traceSum_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.dual_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.entry_eq
