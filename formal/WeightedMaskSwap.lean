import SignTestFrameBase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-! # Transposed masks and the dyadic logarithm in the frame tests -/

open Finset Real

namespace ExplicitRIP.SignTest

variable {I R N : Type} [Fintype R] [Fintype N]

theorem CrossTests.swap {A : Finset (R → ℝ)} {ℓ : ℝ} {Z Y : N → I × R → ℝ}
    (h : CrossTests A ℓ Z Y) : CrossTests A ℓ Y Z := by
  intro P S M hM u v hu hv
  let e := (Equiv.prodComm I I).toEmbedding
  have hM' : M.map e ⊆ S ×ˢ P := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_map.mp ha
    exact mem_product.mpr (mem_product.mp (hM hr)).symm
  have hc : cross Z Y (M.map e) v u = cross Y Z M u v := by
    rw [cross, cross, sum_map]
    exact sum_congr rfl fun r _ ↦ sum_congr rfl fun _ _ ↦ mul_comm _ _
  have ht := h S P (M.map e) hM' v u hv hu
  rwa [hc, card_map, add_comm (S.card:ℝ)] at ht

theorem log_le_clog (n : ℕ) (hn : 0 < n) : log (n:ℝ) ≤ (Nat.clog 2 n:ℝ) := by
  have hpow : (n:ℝ) ≤ (2:ℝ)^(Nat.clog 2 n) :=
    by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have h := log_le_log (Nat.cast_pos.mpr hn) hpow
  rw [log_pow] at h
  exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)))

end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.CrossTests.swap
#print axioms ExplicitRIP.SignTest.log_le_clog
