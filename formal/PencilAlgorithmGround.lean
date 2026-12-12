import PencilAlgorithmChange
import PencilAlgorithmLift
import LineListsProjection
import TracePencilSizes

/-! # Correctness of the evaluated pencil in ground-field coordinates -/

open Module ExplicitRIP.TracePencil ExplicitRIP.LineLists
open scoped Matrix

namespace ExplicitRIP.RipSize.Algorithm.Pencils

variable {K F L E : Type} [Field K] [Fintype K] [DecidableEq K]
  [Field F] [Fintype F] [DecidableEq F] [Field L] [Fintype L] [DecidableEq L]
  [Field E] [Fintype E] [DecidableEq E]
  [Algebra K F] [Algebra F L] [Algebra F E] [Algebra L E]
  {d m n : ℕ}

/-- All three searches for a generator have a prescribed order. -/
def family (W : Listing K) (X : Listing F) (Y : Listing L) (Z : Listing E)
    (hd : d = m*n) (hn : finrank K F = n) (z : F) :
    Matrix (Fin d) (Fin d) K :=
  lowerMatrix X n (reshape (powerEquiv W (generator_ok X hn)) hd)
    (atNode X Y (generator F m Y) (generator F (2*m) Z) z)

/-- The exact matrix hypotheses for the lists, with an arbitrary finite
set of labels U. -/
def Meets {U : Type} [Fintype U] (T : ℝ) (B : U → Matrix (Fin d) (Fin d) K) : Prop :=
  (∀ z, (B z).IsSymm) ∧ ∀ t : K, t ≠ 0 →
    Projection (fun z y ↦ t⁻¹ • (B z *ᵥ y)) (projectionBudget T) (projectionCap U)

variable [IsScalarTower F L E]
variable (W : Listing K) (X : Listing F) (Y : Listing L) (Z : Listing E)
  (hd : d = m*n) (hn : finrank K F = n)
  (hL : finrank F L = m) (hE : finrank F E = 2*m)

theorem family_eq (z : F) :
    family W X Y Z hd hn z =
      (realize X (generator_ok Y hL) (generator_ok Z hE)).matrixOver
        (reshape (powerEquiv W (generator_ok X hn)) hd) z := by
  unfold family
  rw [lowerMatrix_eq X hn]
  refine congrArg (descend _) ?_
  exact atNode_eq X Y (generator_ok Y hL) (generator_ok Z hE) z

include hL hE in
theorem family_meets (hm : 2 ≤ m) (hsize : 3200000*m ≤ n)
    {T : ℝ} (hT : 0 ≤ T) (hq : T^3200 = (Fintype.card F : ℝ)^m) :
    Meets T (family W X Y Z hd hn) := by
  let A := realize X (generator_ok Y hL) (generator_ok Z hE)
  let P := reshape (powerEquiv W (generator_ok X hn)) hd
  have he : family W X Y Z hd hn = A.matrixOver P :=
    funext (family_eq W X Y Z hd hn hL hE)
  rw [he]
  refine ⟨A.matrixOver_symm P, ?_⟩
  intro t ht f S hs D hb
  have hF : 0 < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hS : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hz := size_of_degree K F (m:=m) (by omega) (by rwa [hn])
  refine ((div_le_iff₀ (mul_pos hF hS)).mp
    (A.matrixOver_rate P f t ht S hs D hm hT hq hz hb)).trans_eq ?_
  rw [projectionCap,sub_eq_add_neg,Real.rpow_add hF,Real.rpow_one]
  ring

end ExplicitRIP.RipSize.Algorithm.Pencils

#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.family_eq
#print axioms ExplicitRIP.RipSize.Algorithm.Pencils.family_meets
