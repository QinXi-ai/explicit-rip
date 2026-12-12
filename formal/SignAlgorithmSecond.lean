import SignAlgorithmNext
import SignTestParameters

/-! # Actual sign arrays for all second-seed matrices at the prescribed sizes -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignAlgorithm

lemma scale_blocks {J : ℕ} (hJ : 4 ≤ J) :
    ((J^7 : ℕ) : ℝ) ≤ exp ((J^4 : ℕ) : ℝ) := by
  have h : (4:ℝ) ≤ J := by exact_mod_cast hJ
  push_cast
  rw [show (J : ℝ)^4 = 2 * ((J : ℝ)^4/2) by ring, two_mul,exp_add,← sq]
  calc
    _ ≤ (J : ℝ)^7 * (J/4) := le_mul_of_one_le_right (by positivity) (by linarith)
    _ = ((J : ℝ)^4 / 2)^2 := by ring
    _ ≤ _ := by
      have hm : (J : ℝ)^4/2 ≤ exp ((J : ℝ)^4/2) :=
        (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
      exact pow_le_pow_left₀ (by positivity) hm _

variable {G N I R : Type} [Fintype G] [DecidableEq G] [Fintype N] [Fintype I] [Fintype R]
  [LinearOrder N] [LinearOrder I] [LinearOrder R]

theorem successive_family (s : List G) (hd : s.Nodup) (hu : ∀ g, g ∈ s)
    {J l : ℕ} (hj : 2^160 ≤ J) (hg : Fintype.card G = J^2)
    (hn : (Fintype.card N)^10 = J^111)
    (hi : Fintype.card I = J^7) (hr : Fintype.card R = J^4)
    (hl : 1 + log (Fintype.card I : ℝ) ≤ l) :
    FamilyTests (l : ℝ) (fun g ↦ seed (successive N I R l s g)) := by
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hj
  have : Nonempty I := Fintype.card_pos_iff.mp (hi.symm ▸ Nat.pow_pos hj')
  have : Nonempty R := Fintype.card_pos_iff.mp (hr.symm ▸ Nat.pow_pos hj')
  have : Nonempty N := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (scale_rows hj hn))
  have hn' : 65536 * Fintype.card (I × R) ≤ Fintype.card N := by
    rw [Fintype.card_prod,hi,hr]
    exact scale_rows hj hn
  obtain ⟨hgram,hcross⟩ := successive_pass s hd hn'
    (by rw [hi,hr]; exact scale_blocks (by omega)) (by rw [hg,hr]; exact scale_groups hj') hl
  refine ⟨?_,fun g ↦ hgram g (hu g),?_,fun g a ↦ hcross g (hu g) a (hu a)⟩
  · intro g n i
    cases h : successive N I R l s g n i <;> simp [seed,sign,h]
  · exact fun g ↦ bounded_of_gram (gramCut_le_one hn') (hgram g (hu g))

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.scale_blocks
#print axioms ExplicitRIP.SignAlgorithm.successive_family
