import BruteFrame

/-!
# Including rejected lattice extensions in the exhaustive budget

Compute the two grids once. The counter below also charges every raw
extension inspected at a prefix depth, including those later discarded.
-/

open Finset Filter ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.RipSize.Algorithm.BruteFrame

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The product at each level of `prefixes`, before the image and norm cut. -/
def extensions : List X → ℕ
  | [] => 0
  | _ :: s =>
    let r : ℤ := 8 * Fintype.card X
    extensions s + (prefixes s ×ˢ Icc (-r) r).card

lemma extensions_le (s : List X) :
    extensions s ≤ s.length * (2^(130*Fintype.card X) * (16*Fintype.card X + 1)) := by
  induction s with
  | nil => simp [extensions]
  | cons i s ih =>
    rw [extensions, List.length_cons, Nat.succ_mul]
    apply Nat.add_le_add ih
    rw [card_product, Int.card_Icc]
    exact Nat.mul_le_mul (prefixes_bits s) (by omega)

lemma extension_bits (s : List X) (hs : s.length = Fintype.card X) :
    extensions s ≤ 2^(147 * Fintype.card X + 1) := by
  refine (extensions_le s).trans ?_
  rw [hs]
  refine (Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)).trans ?_
  rw [← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Test visits plus both grids, generated once for reuse. -/
def setup (j : ℕ) :=
  tests j + (extensions (indices (SecondSeed j) ×ˢ indices (BlockIndex j)) +
    extensions (indices (BlockIndex j)))

/-- The optional simultaneous array factor in `selected_polynomial`
already pays for the rejected lattice extensions. -/
theorem setup_le {j : ℕ} (hj : 0 < j) : setup j ≤ arrays j * tests j := by
  have hB := extension_bits (indices (SecondSeed j) ×ˢ indices (BlockIndex j))
    (by simp [List.length_product, Fintype.card_prod])
  have hr := extension_bits (indices (BlockIndex j)) (indices_length _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hB
  rw [Fintype.card_fin] at hr
  have hl : 0 < L j := Nat.pow_pos (batch_pos j)
  have hm : 0 < mF j := by rw [FrameCost.m_eq]; exact Nat.pow_pos (batch_pos j)
  have hrm : rF j ≤ mF j := Nat.le_mul_of_pos_left _ hl
  have hq : 150 ≤ Q j := by
    rw [Q_bits]
    exact le_trans (by decide : 150 ≤ (2:ℕ)^8) (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : 0 < NF j := by unfold NF; positivity
  have hQ := Nat.mul_le_mul_right (mF j) (hq.trans (Nat.le_mul_of_pos_right _ hn))
  have ha : 2 * 2^(147 * mF j + 1) ≤ arrays j := by
    rw [arrays_eq, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hE := (Nat.add_le_add hB
    (hr.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 147 hrm) 1)))).trans
      ((two_mul _).symm.le.trans ha)
  have ha' : 2 ≤ arrays j := (Nat.le_mul_of_pos_right _ (by positivity)).trans ha
  have ht : 2 ≤ tests j := by
    rw [tests_eq]
    exact ((Nat.le_mul_of_pos_right _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.le_add_right _ _)
  exact (Nat.add_le_add_left hE (tests j)).trans (by nlinarith)

theorem selected_setup {D : ℕ} (hD : 0 < D) (a b : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      setup (Slow.level x)^b * d (Slow.exponent D x)^a ≤ q (Slow.exponent D x) := by
  filter_upwards [Slow.eventually_fit hD 1, selected_polynomial hD a b] with x hx hp
  rw [generate_eq] at hp
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (setup_le hx.1) b)).trans hp

end ExplicitRIP.RipSize.Algorithm.BruteFrame

#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.extensions_le
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.extension_bits
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.setup_le
#print axioms ExplicitRIP.RipSize.Algorithm.BruteFrame.selected_setup
