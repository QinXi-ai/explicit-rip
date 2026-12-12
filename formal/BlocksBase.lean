import BlocksEnergy
import ExplicitRip
import EntryAlgorithmActual

/-! # Independent point and modulation supports in every class -/

open Filter Finset ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.RipSize.Blocks
noncomputable section


open ExplicitRIP.SignList ExplicitRIP.Geometry

variable {j E : ℕ} {c : ℝ}

section General

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [CharP F 2] [Fintype ι] [DecidableEq ι] (d : Data F ι c j E)

/-- Each class may select a different set of atoms, with every auxiliary
frame coordinate allowed on each selected atom. -/
theorem classwise (hc : 0 < c) (v : ColIndex F ι j E → ℂ)
    (hv : SmallClasses (baseK E) (unpack v)) :
    Bound d.actual (assemblyBudget c j) v := by
  let B := modulated d.colors.matrix d.label d.u
  have hd : ClassData B := modulated_data _ _ _ (T₀ := (T E : ℝ))
    (by rw [d.hι]) d.flat d.localBounds
  have h := d.cross_bound hc (unpack v) hv
  rw [← d.frame.crossSum_eq_contacts] at h
  have he := d.frame.energy_bound hd (unpack v) (err := crossBudget c j) h
  have ht : 4/3 * SignTest.gramCut (MaskRow j) (SecondSeed j × BlockIndex j) +
      crossBudget c j = assemblyBudget c j := by
    rw [SignTest.gramCut, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, assemblyBudget, gramCost, mF, crossBudget]
    ring
  rw [ht] at he
  unfold Bound Data.actual
  simp only [d.frame.columns_apply, unpack_energy]
  exact he

end General

variable (a : Admissible j E)

def Allowed (v : Fin (2^colBits j E) → ℂ) : Prop :=
  SmallClasses (baseK E) (unpack (v ∘ colIndex a))

/-- A family of pointwise bounds on the generated matrix. -/
def Good (δ : ℝ) : Prop := ∀ v, Allowed a v → Bound (normalize (base j E)) δ v

theorem ordinary {v : Fin (2^colBits j E) → ℂ} {S : Finset (Fin (2^colBits j E))}
    (h : S.card ≤ baseK E) (hv : ∀ i ∉ S, v i = 0) : Allowed a v := by
  apply unpack_small (A := S.map (colIndex a).symm.toEmbedding) (by simpa using h)
  intro i hi
  apply hv
  intro hmem
  exact hi (mem_map.mpr ⟨colIndex a i, hmem, (colIndex a).symm_apply_apply i⟩)

theorem Good.flatRIP {a : Admissible j E} {δ : ℝ} (h : Good a δ) :
    FlatRIP (normalize (base j E)) (baseK E) δ := by
  refine ⟨?_,fun _ hs v hv ↦ h v (ordinary a hs hv)⟩
  intro r i
  rw [Algorithm.normalize,Algorithm.entry,Fintype.card_fin]
  split <;> simp

theorem from_tensor [NeZero j] [NeZero E] {δ : ℝ}
    (h : ∀ v, SmallClasses (baseK E) (unpack v) → Bound (Algorithm.tensor a) δ v) :
    Good a δ := by
  intro v hv
  have hb := (h _ hv).reindex (x := v) (rowIndex a).symm (colIndex a).symm
  have he : (fun i k ↦ Algorithm.tensor a ((rowIndex a).symm i) ((colIndex a).symm k)) =
      normalize (base j E) := by
    funext p i
    rw [tensor_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rwa [← he]

end
end ExplicitRIP.RipSize.Blocks

#print axioms ExplicitRIP.RipSize.Blocks.classwise
#print axioms ExplicitRIP.RipSize.Blocks.ordinary
#print axioms ExplicitRIP.RipSize.Blocks.Good.flatRIP
#print axioms ExplicitRIP.RipSize.Blocks.from_tensor
