import EntryAlgorithmBase
import RipRestrict

/-! # Equality with the analytic tensor matrix and transfer to integer indices -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


open ExplicitRIP.SignList

variable {j E : ℕ} [NeZero j] [NeZero E] (a : Admissible j E)

/-- Use the same two classical mathematical operations as the RIP proof,
but with the generated colors, basis signs, cubic and Walsh coordinates. -/
noncomputable def tensor : BaseRow j E → BaseCol j E → ℂ :=
  (actualFrame j a.level).columns (modulated
    (fun z : FirstColor j E × SecondColor j E ↦
      firstPencil j E z.1 + secondPencil j E z.2)
    (colorPair a) (Binary.modColumns (mod_size a)))

omit [NeZero j] [NeZero E] in
include a in
theorem entry_size :
    T₀ j * Fintype.card (Atom (Scalar j) (m j E) (ModLabel E)) = 2^rowBits j E := by
  rw [Fintype.card_congr (atomIndex a), Fintype.card_fin, ← mul_assoc, RipSize.rows]

theorem tensor_entry (p : BaseRow j E) (i : BaseCol j E) :
    tensor a p i = normalize (base j E) (rowIndex a p) (colIndex a i) := by
  rw [tensor, FrameData.columns, frameBit_eq, Binary.atom_entry,
    timesSign_entry, entry_size a, base_entry]
  rfl

theorem of_tensor {k : ℕ} {δ : ℝ} (h : FlatRIP (tensor a) k δ) :
    FlatRIP (normalize (base j E)) k δ := by
  have hr := (h.reindex_rows (rowIndex a).symm).restrict (colIndex a).symm.toEmbedding
  have he : (fun p i ↦ tensor a ((rowIndex a).symm p) ((colIndex a).symm i)) =
      normalize (base j E) := by
    funext p i
    rw [tensor_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← he]
  exact hr

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.entry_size
#print axioms ExplicitRIP.RipSize.Algorithm.tensor_entry
#print axioms ExplicitRIP.RipSize.Algorithm.of_tensor
