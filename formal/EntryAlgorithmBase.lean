import EntryAlgorithmMiddle
import EntryAlgorithmIndex
import EntryAlgorithmColors
import SignAlgorithmFrame

/-! # The complete binary entry algorithm at the base dimensions -/

open Finset Filter ExplicitRIP.Geometry
open scoped Matrix ComplexConjugate

namespace ExplicitRIP.RipSize.Algorithm


variable {j E : ℕ} (a : Admissible j E)

include a in
theorem mod_size :
    80*j*m j E + 80*j*m j E = 6400*(100*E) := by
  rw [a.field_degree, d]
  omega

/-- The three factors in a single base entry, with their common scalar
normalization removed. No support or vector is an input. -/
def rawBit [NeZero j] [NeZero E] (p : BaseRow j E) (i : BaseCol j E) : Bool :=
  let g := i.1
  let s := i.2.1
  let τ := i.2.2.1
  let B := colorMatrix a g s τ
  timesSign (frameBit j g s τ p.1 i.2.2.2.2)
    (Binary.atomBit (mod_size a) g B p.2 i.2.2.2.1)

def baseAt (a : Admissible j E) : BaseSigns j E :=
  letI : NeZero j := ⟨a.pos.ne'⟩
  letI : NeZero E := ⟨a.E_pos.ne'⟩
  fun r k ↦ rawBit a ((rowIndex a).symm r) ((colIndex a).symm k)

instance (j E : ℕ) : Decidable (Admissible j E) := by
  let p := 4 ≤ j ∧ minimum j ≤ E ∧ increment (Slope.samplerM₂ 4459) j ∣ E ∧
    Slope.samplerM₂ 4459 ≤ batch j
  have e : p ↔ Admissible j E :=
    ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩, fun h ↦ ⟨h.level,h.size,h.multiple,h.sampler⟩⟩
  exact decidable_of_iff p e

/-- The all-positive fallback is used only outside the input conditions
for the finite-field construction. -/
def base (j E : ℕ) : BaseSigns j E :=
  if a : Admissible j E then baseAt a else fun _ _ ↦ true

include a in
theorem base_eq : base j E = baseAt a := by rw [base,dite_eq_left a]

/-- The Boolean entry formula stated on the natural product indices. -/
theorem base_entry [NeZero j] [NeZero E] (p : BaseRow j E) (i : BaseCol j E) :
    normalize (base j E) (rowIndex a p) (colIndex a i) =
      entry (2^rowBits j E) (rawBit a p i) := by
  rw [base_eq a, normalize, baseAt]
  simp only [Equiv.symm_apply_apply]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.rawBit
#print axioms ExplicitRIP.RipSize.Algorithm.baseAt
#print axioms ExplicitRIP.RipSize.Algorithm.base
#print axioms ExplicitRIP.RipSize.Algorithm.base_eq
#print axioms ExplicitRIP.RipSize.Algorithm.base_entry
