import SignAlgorithmCountSize
import SignAlgorithmFrame

/-!
# Dimension-dependent counts for the actual frame generator

The numerical envelope counts the dominant enumerations. Its squares
allow a scan of the raw bins for each output key of a finite-set image.
Local arithmetic on the bins and bit strings is analyzed in FRAME_COST.md.
-/

open Finset ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.RipSize.Algorithm.FrameCost

def firstVisits (j : ℕ) :=
  2 * (firstCandidates (BatchIndex j) (FirstSeed j)).length *
    Fintype.card (FirstSeed j → Option Bool)

def gramVisits (j : ℕ) := (pairGrid (SecondSeed j) (BlockIndex j)).card

def maskVisits (j : ℕ) :=
  trials (SecondSeed j) (BlockIndex j) * Fintype.card (Finset (SecondSeed j)) ^ 2

def setup (j : ℕ) :=
  firstVisits j + 2 * Q j * NF j * mF j * (gramVisits j ^ 2 + Q j * maskVisits j)

lemma m_eq (j : ℕ) : mF j = batch j^11 := (pow_add (batch j) 7 4).symm

lemma l_le_m (j : ℕ) : L j ≤ mF j := Nat.le_mul_of_pos_right _ (Nat.pow_pos (batch_pos j))

lemma n_le (j : ℕ) : NF j ≤ batch j^12 := by
  rw [NF,batch,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem firstVisits_bound (j : ℕ) : firstVisits j ≤ 2^(4*batch j^3) := by
  rw [firstVisits,firstCandidates_length,ternary_count,Fintype.card_fin,Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 3 ≤ (2:ℕ)^2 by decide) _)).trans ?_
  rw [← pow_mul,← pow_succ',← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h : K j ≤ batch j^3 := Nat.pow_le_pow_right (batch_pos j) (by decide : 2 ≤ 3)
  have he : batch j * K j = batch j^3 := (pow_succ' (batch j) 2).symm
  have hp : 0 < batch j^3 := Nat.pow_pos (batch_pos j)
  omega

theorem gramVisits_bound (j : ℕ) : gramVisits j ≤ 2^(130*mF j) := by
  have hx := prefixes_bits (indices (SecondSeed j) ×ˢ indices (BlockIndex j))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hx
  exact hx

theorem maskVisits_bound (j : ℕ) : maskVisits j ≤ 2^(264*mF j) := by
  have hx := trials_bits (I:=SecondSeed j) (R:=BlockIndex j)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hx
  rw [maskVisits,Fintype.card_finset,Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ hx).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hl := l_le_m j
  unfold mF at *
  omega

lemma countBits_bound (j : ℕ) :
    countBits (Q j) (NF j) (L j) (rF j) ≤ 267 * batch j^23 := by
  have h (i) (hi : i ≤ 23) : batch j^i ≤ batch j^23 :=
    Nat.pow_le_pow_right (batch_pos j) hi
  have hn : NF j * mF j ≤ batch j^23 := by
    rw [m_eq]
    exact (Nat.mul_le_mul_right _ (n_le j)).trans_eq (pow_add _ 12 11).symm
  have hm := h 11 (by decide)
  have hq := h 2 (by decide)
  have hl := h 7 (by decide)
  have he : L j ^ 2 ≤ batch j^23 := by rw [L,← pow_mul]; exact h _ (by decide)
  have hp : 0 < batch j^23 := Nat.pow_pos (batch_pos j)
  rw [← m_eq] at hm
  unfold countBits Q
  unfold mF at hm hn
  unfold L at hm hn he ⊢
  omega

end ExplicitRIP.RipSize.Algorithm.FrameCost

#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.firstVisits_bound
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.gramVisits_bound
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.maskVisits_bound
#print axioms ExplicitRIP.RipSize.Algorithm.FrameCost.countBits_bound
