import SignAlgorithmFirst
import SignAlgorithmSecond
import RipAlgorithmBatch

/-! # Both deterministic sign generators at the dimensions of the frame -/

open Finset Real ExplicitRIP.SignAlgorithm ExplicitRIP.SignTest ExplicitRIP.SignList

namespace ExplicitRIP.RipSize.Algorithm

abbrev FrameGroupIndex (j : ℕ) := BatchIndex j × BatchIndex j

/-- Tensor coordinates other than the selected batch, in increasing order. -/
def other {n m : ℕ} (p : Fin n) : Fin (m^(n-1)) ≃ Other p (Fin m) :=
  match n with
  | 0 => Fin.elim0 p
  | _+1 => finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (finSuccAboveEquiv p) (Equiv.refl _))

def walshLabel (j : ℕ) : FirstSeed j ≃ (Fin (80*j) → Bool) :=
  ((finCongr (K_bits j)).trans finFunctionFinEquiv.symm).trans
    (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

def firstTable (j : ℕ) : BatchIndex j × FirstSeed j → Bool :=
  firstSigns (BatchIndex j) (walshLabel j)

theorem firstTable_pass (j : ℕ) :
    TotalList (SignList.entry (walsh (walshLabel j)) (firstTable j)) := by
  apply firstSigns_total
  rw [Fintype.card_fin,Fintype.card_fin,K]
  exact Nat.le_self_pow (by decide) _

/-- The prescribed integer threshold of the signed-support test. -/
theorem firstTable_threshold (j : ℕ) :
    firstPass (walshLabel j) (firstTable j) = true ∧
    SignedTests (SignList.entry (walsh (walshLabel j)) (firstTable j)) (K j)
      (256 * (1 + (Nat.clog 2 (K j) : ℝ))) := by
  have h : firstPass (walshLabel j) (firstTable j) = true := by
    apply firstSigns_pass
    rw [Fintype.card_fin,Fintype.card_fin,K]
    exact Nat.le_self_pow (by decide) _
  exact ⟨h,by simpa only [Fintype.card_fin] using (firstPass_iff _ _).mp h⟩

def secondOrder (j : ℕ) : List (FrameGroupIndex j) :=
  (indices (BatchIndex j) ×ˢ indices (BatchIndex j)).reverse

def secondTable (j : ℕ) : FrameGroupIndex j → Seeds (MaskRow j) (SecondSeed j) (BlockIndex j) :=
  successive (MaskRow j) (SecondSeed j) (BlockIndex j)
    (1 + Nat.clog 2 (L j)) (secondOrder j)

theorem secondTable_pass (j : ℕ) (hj : 4 ≤ j) :
    FamilyTests (ell j) (fun g ↦ seed (secondTable j g)) := by
  have h : 2^160 ≤ batch j := Nat.pow_le_pow_right (by decide) (by omega)
  have he : ell j = ((1 + Nat.clog 2 (L j) : ℕ) : ℝ) := by simp [ell]
  rw [he]
  apply successive_family (secondOrder j) _ _ h
  · rw [Fintype.card_prod,Fintype.card_fin,sq]
  · rw [Fintype.card_fin]
    exact NF_size j
  · exact Fintype.card_fin _
  · exact Fintype.card_fin _
  · rw [Fintype.card_fin,← he]
    exact add_le_add le_rfl (log_le_clog _ (Nat.pow_pos (batch_pos j)))
  · simpa [secondOrder] using
      (ordered_nodup (BatchIndex j)).product (ordered_nodup (BatchIndex j))
  · rintro ⟨b,i⟩
    simp [secondOrder,List.mem_product]

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.firstTable_pass
#print axioms ExplicitRIP.RipSize.Algorithm.firstTable_threshold
#print axioms ExplicitRIP.RipSize.Algorithm.secondTable_pass
