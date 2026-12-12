import PencilCostSearch
import PencilAlgorithmChange
import PencilAlgorithmLift

/-! # Search lengths and exponent sizes of the trace and coordinate steps -/

open Finset Module ExplicitRIP.RipSize.Algorithm.Pencils
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {K F L E : Type} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  [Field L] [Fintype L] [DecidableEq L] {m n d : ℕ}

omit [Field F] [DecidableEq F] in
theorem dual_scan (Y : Listing L) (a : L) (i : Fin m) (F : Type) [Fintype F] :
    let r := scan (fun x : L ↦ decide (∀ j : Fin m,
      traceSum F m (x * a^j.val) = if j = i then 1 else 0)) Y.all
    r.1.getD 0 = dual F Y a i ∧ r.2 ≤ Fintype.card L :=
  pick_scan Y _

theorem adjoint_scan [Algebra K F] (Y : Listing F) (n : ℕ)
    (P : (Fin d → K) ≃ₗ[K] (Fin m → F)) (y : Fin d → K) :
    let r := scan (fun z : Fin m → F ↦ decide (∀ p : Fin d → K,
      traceSum K n (P p ⬝ᵥ z) = algebraMap K F (p ⬝ᵥ y))) (Y.words m).all
    r.1.getD 0 = adjoint Y n P y ∧ r.2 ≤ Fintype.card F ^ m := by
  have h := pick_scan (Y.words m) fun z ↦ ∀ p : Fin d → K,
    traceSum K n (P p ⬝ᵥ z) = algebraMap K F (p ⬝ᵥ y)
  rwa [Fintype.card_fun,Fintype.card_fin] at h

omit [Field L] [DecidableEq L] in
/-- All m trace-dual vectors, with one field candidate and m tests each. -/
theorem dual_cases (Y : Listing L) (m : ℕ) :
    Fintype.card (Fin m) * Y.all.length * Fintype.card (Fin m) = m^2 * Fintype.card L := by
  rw [Listing.all_length,Fintype.card_fin]
  ring

omit [Field K] [Field F] [DecidableEq F] in
/-- All ground-coordinate columns of the dual map. The equality uses
only the size relation |F|^m = |K|^d = q. -/
theorem adjoint_cases (Y : Listing F) (h : Fintype.card F ^ m = Fintype.card K ^ d) :
    Fintype.card (Fin d) * (Y.words m).all.length * Fintype.card (Fin d → K) =
      d * (Fintype.card K ^ d)^2 := by
  rw [words_length,Fintype.card_fun,Fintype.card_fin,h,sq,mul_assoc]

omit [Field F] [DecidableEq F] in
/-- A field element of the quadratic extension has exactly q² candidate
coefficient vectors. The matrix has m² such entries. -/
theorem lift_cases (X : Listing F) (m : ℕ) :
    Fintype.card (Fin m × Fin m) * (X.words (2*m)).all.length =
      m^2 * (Fintype.card F ^ m)^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,words_length,← pow_mul,mul_comm m 2,sq]

omit [DecidableEq F] [DecidableEq L] in
/-- The same bound covers Frobenius powers in each trace and in both
factors of the Moore formula. -/
theorem frobenius_exponent [Algebra F L] (h : finrank F L = m) {i : ℕ} (hi : i < m) :
    Fintype.card F ^ i < Fintype.card L := by
  rw [Module.card_eq_pow_finrank (K:=F) (V:=L),h]
  exact Nat.pow_lt_pow_right Fintype.one_lt_card hi

omit [DecidableEq F] [DecidableEq L] in
theorem power_degree [Algebra F L] (h : finrank F L = m) :
    m < Fintype.card L := by
  rw [Module.card_eq_pow_finrank (K:=F),h]
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left Fintype.one_lt_card _)

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.dual_scan
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.adjoint_scan
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.dual_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.adjoint_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.lift_cases
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.frobenius_exponent
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.power_degree
