import TracePencilVector

/-! # Specialization at the generator

The normalized point (y,p) codes a single element of the quadratic
extension. Its successive Frobenius powers are the values of the
coordinate polynomials at the power basis generator.
-/

open Module Polynomial
open scoped Matrix

namespace ExplicitRIP.TracePencil
noncomputable section

variable {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E]
  {m : ℕ}

/-- Uniqueness of expansion in the two independent elements 1 and θ. -/
private lemma independent_pair {θ : E} (hθ : θ ∉ Set.range (algebraMap L E))
    (a b c d : L)
    (h : algebraMap L E a + θ * algebraMap L E b =
      algebraMap L E c + θ * algebraMap L E d) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hne
    apply hθ
    refine ⟨(c-a)/(b-d), ?_⟩
    have hn : algebraMap L E (b-d) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap L E).injective).mpr (sub_ne_zero.mpr hne)
    rw [map_div₀, div_eq_iff hn, map_sub, map_sub, mul_sub, sub_eq_sub_iff_add_eq_add]
    exact h.symm.trans (add_comm _ _)
  rw [hbd] at h
  exact ⟨(algebraMap L E).injective (add_right_cancel h), hbd⟩

variable [Finite L]

/-- The input parameter Z, with p in the given basis and y in its trace dual. -/
def code (b : Basis (Fin m) F L) (θ : E) (x : Point F m) : E :=
  algebraMap L E (b.equivFun.symm x.2) +
    θ * algebraMap L E (b.traceDual.equivFun.symm x.1)

theorem code_injective (b : Basis (Fin m) F L) (θ : E)
    (hθ : θ ∉ Set.range (algebraMap L E)) : Function.Injective (code b θ) := by
  intro x x' h
  have he := independent_pair hθ (b.equivFun.symm x.2) (b.traceDual.equivFun.symm x.1)
    (b.equivFun.symm x'.2) (b.traceDual.equivFun.symm x'.1) h
  exact Prod.ext (b.traceDual.equivFun.symm.injective he.2) (b.equivFun.symm.injective he.1)

variable [Fintype F] [Algebra F E] [Finite E]

private lemma frob_eval (i : ℕ) (z : E) : z^(Fintype.card F ^ i) =
    (FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) z := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

private lemma frob_add (F : Type) [Field F] [Fintype F] [Algebra F E]
    (i : ℕ) (u v : E) : (u+v)^(Fintype.card F ^ i) =
    u^(Fintype.card F ^ i) + v^(Fintype.card F ^ i) := by
  rw [frob_eval, frob_eval, frob_eval, map_add]

variable [IsScalarTower F L E]

omit [Finite L] in
private lemma frob_coordinates (b : Basis (Fin m) F L) (θ : E) (v : Fin m → F) (i : ℕ) :
    (θ * algebraMap L E (b.equivFun.symm v))^(Fintype.card F ^ i) =
      ∑ j, (θ * algebraMap L E (b j))^(Fintype.card F ^ i) * algebraMap F E (v j) := by
  simp only [frob_eval, Basis.equivFun_symm_apply, Algebra.smul_def, map_sum, map_mul,
    ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ac_rfl

/-- At θ the i-th coordinate is the i-th H-Frobenius conjugate of Z. -/
theorem curve_special (b : Basis (Fin m) F L) (pb : PowerBasis F E)
    (x : Point F m) (i : Fin m) :
    (curve (moore E b) (pencil b pb) x i).eval pb.gen =
      code b pb.gen x ^ (Fintype.card F ^ i.val) := by
  rw [curve_eval, pencil_eval, Matrix.mulVec_mulVec, moore_transfer, code, frob_add F,
    ← one_mul (algebraMap L E (b.equivFun.symm x.2)), frob_coordinates, frob_coordinates]
  simp only [one_mul, encode, Matrix.mulVec, dotProduct, scaledDual_apply, moore,
    Matrix.of_apply, Function.comp_apply]

end
end ExplicitRIP.TracePencil
