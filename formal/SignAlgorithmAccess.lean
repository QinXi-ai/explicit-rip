import SignAlgorithmCalls
import SignAlgorithmSetup
import AccessCostBase

/-!
# Cached frame signs and the connection to the entry-access budget

The setup expression counts dominant loop visits. The hand analysis
of bit operations per visit is given separately in FRAME_COST.md.
-/

open Finset ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.RipSize.Algorithm.FrameCost

def stored (j : ℕ) := batch j * K j + Q j * NF j * mF j

theorem stored_eq (j : ℕ) :
    stored j = Fintype.card (BatchIndex j × FirstSeed j) +
      Fintype.card (FrameGroupIndex j × MaskRow j × SecondSeed j × BlockIndex j) := by
  simp only [stored,FrameGroupIndex,Fintype.card_prod,Fintype.card_fin,Q,mF,sq,mul_assoc]

theorem stored_bound (j : ℕ) : stored j ≤ 2 * batch j^25 := by
  rw [stored,two_mul,Q,K,m_eq]
  apply Nat.add_le_add
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right (batch_pos j) (by decide)
  · refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (n_le j))).trans_eq ?_
    rw [← pow_add,← pow_add]

theorem order_length (j : ℕ) : (secondOrder j).length = Q j := by
  simp [secondOrder,List.length_product,Q,sq]

theorem cached_entry (j : ℕ) [NeZero j] (hj : 4 ≤ j) :
    let data := frameTables j
    ∀ a s τ z i, (actualFrame j hj).A a s τ z i =
      entry (T₀ j) (FrameTables.bit j data a s τ z i) :=
  frameBit_eq j hj

theorem setup_access (j : ℕ) : setup j ≤ Access.setup 284 j := setup_bound j

/-- Transfer a separate per-visit factor to the entry-access expression. -/
theorem setup_charge {j E k : ℕ} (h : Admissible j E) (hk : 284 ≤ k) :
    setup j * batch j^k ≤ Access.charge k j E := by
  have hJ : batch j ≤ d E := by
    refine le_trans (b:=minimum j) ?_ (h.size.trans ?_)
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.le_mul_of_pos_left _ (by decide)
  refine Nat.mul_le_mul ((setup_bound j).trans ?_) (Nat.pow_le_pow_left hJ _)
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk)

end ExplicitRIP.RipSize.Algorithm.FrameCost

#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.stored_eq
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.stored_bound
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.order_length
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.cached_entry
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.setup_access
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.setup_charge
