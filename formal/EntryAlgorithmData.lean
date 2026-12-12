import EntryAlgorithmRates
import BlocksBase

/-! # The Boolean program realizes the matrix in the proof

This module fixes every label order, including the order on each
restricted dual. The estimates are then applied to these same data.
-/

open Filter Finset ExplicitRIP.Geometry

namespace ExplicitRIP.RipSize.Algorithm
noncomputable section

variable {j E : ℕ} [NeZero j] [NeZero E] {c : ℝ} {a : Admissible j E}

/-- All components are specified by the program. The two sampler bounds
and the modulation bound are proofs about those components. -/
def Checks.data (h : Checks a c) : Data (Scalar j) (ModLabel E) c j E where
  admissible := a
  hF := scalar_card j
  hι := label_card E
  frame := actualFrame j a.level
  colors := tables a h.first h.second
  frequencyIndex := freqIndex a
  u := Binary.modColumns (mod_size a)
  flat := by
    have he := Binary.modColumns_flat (mod_size a)
    rw [show Fintype.card (Binary.Scalar (100*E)) = T E from label_card E] at he
    exact he
  localBounds := h.modulation

theorem Checks.label (h : Checks a c) : h.data.label = colorPair a := by
  funext g s τ x
  change (shortTable j E s
      (freqIndex a g (resFreq (dirSpace (a.coordinates (Scalar j)) g) x)), longTable a τ x) =
    (shortTable j E s (restriction a g x), longTable a τ x)
  rw [restriction_eq]

theorem Checks.actual (h : Checks a c) : h.data.actual = tensor a := by
  rw [Data.actual,h.label]
  rfl

theorem Checks.entry (h : Checks a c) (p : BaseRow j E) (i : BaseCol j E) :
    h.data.actual p i = normalize (base j E) (rowIndex a p) (colIndex a i) := by
  rw [h.actual,tensor_entry]

theorem Checks.classwise (h : Checks a c) (hc : 0 < c) :
    Blocks.Good a (assemblyConst c / (4:ℝ)^j) := by
  apply Blocks.from_tensor
  intro v hv
  rw [← h.actual]
  exact (Blocks.classwise h.data hc v hv).mono (total_budget hc.le j)

theorem Checks.rip (h : Checks a c) (hc : 0 < c) :
    FlatRIP (normalize (base j E)) (baseK E) (assemblyConst c / (4:ℝ)^j) :=
  (h.classwise hc).flatRIP

end
end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.Checks.label
#print axioms ExplicitRIP.RipSize.Algorithm.Checks.actual
#print axioms ExplicitRIP.RipSize.Algorithm.Checks.entry
#print axioms ExplicitRIP.RipSize.Algorithm.Checks.classwise
#print axioms ExplicitRIP.RipSize.Algorithm.Checks.rip
