import WordFrameChoice
import EntryAlgorithmData
import SlowResize

/-! # The full-support theorem for the least-word frame variant

Only the choice of the two frame tables changes. The new tables are
fixed before the indices of an entry, and before the sparse support.
The argument uses the analytic theorem for the actual tensor again.
-/

open Filter ExplicitRIP.SignAlgorithm ExplicitRIP.SignTest ExplicitRIP.SignList
open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded.Construction
noncomputable section

variable {j E : ℕ}

section
variable [NeZero j] [NeZero E] (a : Admissible j E)

def frame (j : ℕ) [NeZero j] (hj : 4 ≤ j) : FrameAt (Scalar j) j :=
  FrameData.build (batches j) (fun b ↦ other b) (scalarFactor_spec j)
    (walsh_flat (walshLabel j)) (chosenFirst_pass j) (chosenSecond_pass j hj)
    (by
      rw [Fintype.card_fin]
      exact add_le_add le_rfl (log_le_clog _ (Nat.pow_pos (batch_pos j))))

theorem frame_eq (hj : 4 ≤ j) (g : Scalar j) (s : FirstSeed j) (τ : SecondSeed j)
    (z : ScalarRow j × SeedRow j × MaskRow j) (i : FrameIndex j) :
    (frame j hj).A g s τ z i =
      Algorithm.entry (T₀ j) (FrameTables.bit j (chosenFrameTables j) g s τ z i) := by
  change frameEntry (scalarFactor j)
    (seedEntry (fun b ↦ other b) (walsh (walshLabel j)) (chosenFrameTables j).first)
    (fun g ↦ seed ((chosenFrameTables j).second g)) (batches j g) s τ z i = _
  rw [frameEntry,scalarBit_eq,insertSign_eq]
  simp only [seed,Fintype.card_fin,← Nat.cast_pow]
  exact productBit_eq _ _ _ _ _ _ (insertSign_abs _ _ _ _ _ _)

def raw (p : BaseRow j E) (i : BaseCol j E) : Bool :=
  let g := i.1
  let s := i.2.1
  let τ := i.2.2.1
  timesSign (FrameTables.bit j (chosenFrameTables j) g s τ p.1 i.2.2.2.2)
    (Binary.atomBit (mod_size a) g (colorMatrix a g s τ) p.2 i.2.2.2.1)

end

def signs (j E : ℕ) : BaseSigns j E :=
  if a : Admissible j E then
    letI : NeZero j := ⟨a.pos.ne'⟩
    letI : NeZero E := ⟨a.E_pos.ne'⟩
    fun r k ↦ raw a ((rowIndex a).symm r) ((colIndex a).symm k)
  else fun _ _ ↦ true

section
variable [NeZero j] [NeZero E] {a : Admissible j E} {c : ℝ}

theorem signs_eq (a : Admissible j E) (p : Fin (2^rowBits j E)) (i : Fin (2^colBits j E)) :
    signs j E p i = raw a ((rowIndex a).symm p) ((colIndex a).symm i) := by
  rw [signs,dite_eq_left a]

def data (h : Checks a c) : Data (Scalar j) (ModLabel E) c j E :=
  { h.data with frame := frame j a.level }

theorem actual_entry (h : Checks a c) (p : BaseRow j E) (i : BaseCol j E) :
    (data h).actual p i = normalize (signs j E) (rowIndex a p) (colIndex a i) := by
  have hl : (data h).label = colorPair a := h.label
  rw [Data.actual,hl]
  change (frame j a.level).columns (modulated
    (fun z : FirstColor j E × SecondColor j E ↦ firstPencil j E z.1 + secondPencil j E z.2)
    (colorPair a) (Binary.modColumns (mod_size a))) p i = _
  rw [FrameData.columns,frame_eq,Binary.atom_entry,timesSign_entry,entry_size a]
  rw [Algorithm.normalize,signs_eq a,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem signs_rip (h : Checks a c) (hc : 0 < c) :
    FlatRIP (normalize (signs j E)) (baseK E) (assemblyConst c / (4:ℝ)^j) := by
  have h₀ := ((data h).actual_rip hc).mono le_rfl (total_budget hc.le j)
  have hr := (h₀.reindex_rows (rowIndex a).symm).restrict (colIndex a).symm.toEmbedding
  have he : (fun p i ↦ (data h).actual ((rowIndex a).symm p) ((colIndex a).symm i)) =
      normalize (signs j E) := by
    funext p i
    rw [actual_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← he]
  exact hr

end

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ E : ℕ,
      minimum j ≤ E → increment multiplier j ∣ E →
      FlatRIP (normalize (signs j E)) (baseK E) (C/(4:ℝ)^j) := by
  obtain ⟨c,hc,hb⟩ := eventually_checks
  refine ⟨assemblyConst c,assemblyConst_pos hc.le,?_⟩
  filter_upwards [eventually_admissible,hb] with j ha hh E hE hd
  have a := ha E hE hd
  let : NeZero j := ⟨a.pos.ne'⟩
  let : NeZero E := ⟨a.E_pos.ne'⟩
  exact signs_rip (hh E a) hc

end
end ExplicitRIP.Bounded.Construction

#print axioms ExplicitRIP.Bounded.Construction.frame_eq
#print axioms ExplicitRIP.Bounded.Construction.actual_entry
#print axioms ExplicitRIP.Bounded.Construction.signs_rip
#print axioms ExplicitRIP.Bounded.Construction.uniform
