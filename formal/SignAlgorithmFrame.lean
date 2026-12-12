import SignAlgorithmInsertion
import SignAlgorithmScalar
import ResizeAlgorithmBase

/-!
# The generated frame and its exact Boolean entries

Both tables are selected before any input vector or sparse support.
The scalar factor is obtained by a trace in the binary power basis.
The insertion uses the signed Walsh tensor on the other batch coordinates.
-/

open Finset Real ExplicitRIP.SignAlgorithm ExplicitRIP.SignTest

namespace ExplicitRIP.RipSize.Algorithm

structure FrameTables (j : ℕ) where
  first : BatchIndex j × FirstSeed j → Bool
  second : FrameGroupIndex j → Seeds (MaskRow j) (SecondSeed j) (BlockIndex j)

def frameTables (j : ℕ) : FrameTables j := ⟨firstTable j,secondTable j⟩

def productBit (p : Bool) (z : ℤ) (q : Bool) : Bool := decide (sgn p * z * sgn q = 1)

lemma productBit_eq (a b c : ℕ) (p q : Bool) (z : ℤ) (hz : |(z : ℝ)| = 1) :
    ((sign p / √(a : ℝ) * ((z : ℝ) / √(b : ℝ)) * (sign q / √(c : ℝ)) : ℝ) : ℂ) =
      entry (a*b*c) (productBit p z q) := by
  have he : z = 1 ∨ z = -1 := by exact_mod_cast (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hz
  rw [div_mul_div_comm,div_mul_div_comm,← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
  cases p <;> cases q <;> rcases he with rfl|rfl <;>
    norm_num [entry,productBit,sgn,sign,div_eq_mul_inv]

variable (j : ℕ) [NeZero j]

def FrameTables.bit (A : FrameTables j) (a : Scalar j) (s : FirstSeed j) (τ : SecondSeed j)
    (z : ScalarRow j × SeedRow j × MaskRow j) (i : FrameIndex j) : Bool :=
  let g := batches j a
  productBit (scalarBit j g z.1) (insertSign j A.first g s z.2.1 i.1)
    (A.second g z.2.2 (τ,i.2))

def frameBit := FrameTables.bit j (frameTables j)

noncomputable def actualFrame (hj : 4 ≤ j) : FrameAt (Scalar j) j :=
  SignList.FrameData.build (batches j) (fun b ↦ other b) (scalarFactor_spec j)
    (SignList.walsh_flat (walshLabel j)) (firstTable_pass j) (secondTable_pass j hj)
    (by
      rw [Fintype.card_fin]
      exact add_le_add le_rfl (log_le_clog _ (Nat.pow_pos (batch_pos j))))

theorem frameBit_eq (hj : 4 ≤ j) (a : Scalar j) (s : FirstSeed j) (τ : SecondSeed j)
    (z : ScalarRow j × SeedRow j × MaskRow j) (i : FrameIndex j) :
    (actualFrame j hj).A a s τ z i = entry (T₀ j) (frameBit j a s τ z i) := by
  change SignList.frameEntry (scalarFactor j)
    (SignList.seedEntry (fun b ↦ other b) (SignList.walsh (walshLabel j)) (firstTable j))
    (fun g ↦ seed (secondTable j g)) (batches j a) s τ z i = _
  rw [SignList.frameEntry,scalarBit_eq,insertSign_eq]
  simp only [seed,Fintype.card_fin,← Nat.cast_pow]
  exact productBit_eq _ _ _ _ _ _ (insertSign_abs _ _ _ _ _ _)

theorem frameBit_spec (hj : 4 ≤ j) :
    ∃ D : FrameAt (Scalar j) j, D.e = batches j ∧
      ∀ a s τ z i, D.A a s τ z i = entry (T₀ j) (frameBit j a s τ z i) :=
  ⟨actualFrame j hj,rfl,frameBit_eq j hj⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.productBit_eq
#print axioms ExplicitRIP.RipSize.Algorithm.frameBit_eq
#print axioms ExplicitRIP.RipSize.Algorithm.frameBit_spec
