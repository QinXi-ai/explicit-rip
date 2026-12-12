import SlopePopularNeighborhood

/-! # Popular sums and quotients from common neighbors

A common neighbor b of a and a' gives two elements of C with known sum,
and two elements of D with known quotient. In both cases the first
coordinate determines b, so the same lower bound applies to both fibers.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Slope.Popular
noncomputable section

variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {W : ℝ}

/-- Left endpoints over the fixed right endpoint b. -/
def near (A C D : Finset F) (α β θ b : F) : Finset F :=
  A.filter fun a ↦ α*a + β*b ∈ C ∧ (1-θ*b)/a ∈ D ∧ a*(1-θ*b) ≠ 0

lemma near_sum (A B C D : Finset F) (α β θ : F) :
    ((fourPairs A B C D α β θ).card : ℝ) =
      ∑ b ∈ B, ((near A C D α β θ b).card : ℝ) := by
  simp only [fourPairs, near, card_filter, sum_product, Nat.cast_sum]
  rw [sum_comm]

lemma near_ne_zero {A C D : Finset F} {α β θ b a : F}
    (h : a ∈ near A C D α β θ b) : a ≠ 0 :=
  left_ne_zero_of_mul (mem_filter.mp h).2.2.2

variable [Fintype F]

/-- Values admitting at least τ representations by pairs of elements of C. -/
def frequent (C : Finset F) (f : F × F → F) (τ : ℝ) : Finset F :=
  univ.filter fun z ↦ τ ≤ (((C ×ˢ C).filter fun p ↦ f p = z).card : ℝ)

omit [Field F] in
lemma frequent_cost (C : Finset F) (f : F × F → F) (τ : ℝ) :
    τ * (frequent C f τ).card ≤ (C.card : ℝ)^2 := by
  let count (z : F) : ℝ := ((C ×ˢ C).filter fun p ↦ f p = z).card
  calc
    _ = ∑ _z ∈ frequent C f τ, τ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ z ∈ frequent C f τ, count z :=
      sum_le_sum fun _ hz ↦ (mem_filter.mp hz).2
    _ ≤ ∑ z, count z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ = _ := by
      simpa only [sum_const, nsmul_eq_mul, mul_one, card_product, Nat.cast_mul, sq, count]
        using sum_fiberwise (C ×ˢ C) f (fun _ ↦ (1 : ℝ))

omit [Field F] in
lemma frequent_of_injection (C : Finset F) (f : F × F → F) {τ : ℝ} (z : F)
    (T : Finset F) (hT : τ ≤ T.card) (g : F → F × F)
    (hg : ∀ t ∈ T, (g t).1 ∈ C ∧ (g t).2 ∈ C ∧ f (g t) = z)
    (hi : Set.InjOn g T) : z ∈ frequent C f τ := by
  refine mem_filter.mpr ⟨mem_univ _, hT.trans (Nat.cast_le.mpr ?_)⟩
  apply card_le_card_of_injOn g _ hi
  intro t ht
  obtain ⟨h₁, h₂, he⟩ := hg t ht
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁, h₂⟩, he⟩

omit [Field F] in
lemma frequent_bound (C : Finset F) (f : F × F → F) (S : Finset F)
    (hN : 0 < N) (hW : 0 < W) (hC : C.card ≤ N) (hs : (N : ℝ)/(4*W) ≤ S.card) :
    ((frequent C f (threshold N W)).card : ℝ) ≤ popL W * S.card / 32 := by
  have hp : 0 < threshold N W := by unfold threshold; positivity
  calc
    _ ≤ 32 * N * W^2 := by
      apply le_of_mul_le_mul_left _ hp
      refine (frequent_cost C f _).trans ?_
      refine (pow_le_pow_left₀ (by positivity : 0 ≤ (C.card : ℝ))
        (show (C.card : ℝ) ≤ N by exact_mod_cast hC) 2).trans_eq ?_
      unfold threshold
      field_simp
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hs) (sq_nonneg W)
      unfold popL
      linarith only [h]

variable {A B C D : Finset F} {α β θ x y : F}

lemma sum_frequent [CharP F 2] (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : Good B (near A C D α β θ) N W x y) :
    x+y ∈ frequent C (fun p ↦ (p.1+p.2)/α) (threshold N W) := by
  refine frequent_of_injection _ _ _ _ h (fun b ↦ (α*x+β*b, α*y+β*b)) ?_ ?_
  · intro b hb
    obtain ⟨_, hx, hy⟩ := mem_filter.mp hb
    refine ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hy).2.1, ?_⟩
    dsimp only
    rw [div_eq_iff hα, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero,
      ← mul_add, mul_comm]
  · intro b _ b' _ he
    exact mul_left_cancel₀ hβ (add_left_cancel (Prod.mk.inj he).1)

lemma quotient_frequent (hθ : θ ≠ 0) (h : Good B (near A C D α β θ) N W x y) :
    y/x ∈ frequent D (fun p ↦ p.1/p.2) (threshold N W) := by
  refine frequent_of_injection _ _ _ _ h (fun b ↦ ((1-θ*b)/x, (1-θ*b)/y)) ?_ ?_
  · intro b hb
    obtain ⟨_, hx, hy⟩ := mem_filter.mp hb
    refine ⟨(mem_filter.mp hx).2.2.1, (mem_filter.mp hy).2.2.1, ?_⟩
    exact div_div_div_cancel_left₀ _ _ (right_ne_zero_of_mul (mem_filter.mp hx).2.2.2)
  · intro b hb b' _ he
    have hx := near_ne_zero (mem_filter.mp hb).2.1
    exact mul_left_cancel₀ hθ (sub_right_inj.mp ((div_left_inj₀ hx).mp (Prod.mk.inj he).1))

/-- Adding through a common partner gives a different representation of
the same endpoint sum for every choice of partner. -/
lemma add_bound [CharP F 2] (hα : α ≠ 0) (hβ : β ≠ 0)
    (hN : 0 < N) (hW : 0 < W) (hC : C.card ≤ N)
    (S V : Finset F) (hs : (N : ℝ)/(4*W) ≤ S.card)
    (h : ∀ x ∈ S, ∀ y ∈ S, (S.card : ℝ)/2 ≤
      (V.filter fun z ↦ Good B (near A C D α β θ) N W x z ∧
        Good B (near A C D α β θ) N W y z).card) :
    ((S+S).card : ℝ) ≤ (popL W)^2 * S.card := by
  let P := frequent C (fun p ↦ (p.1+p.2)/α) (threshold N W)
  have hin : S+S ⊆ frequent P (fun p ↦ p.1+p.2) ((S.card : ℝ)/2) := by
    intro w hw
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw
    refine frequent_of_injection _ _ _ _ (h x hx y hy) (fun z ↦ (x+z, y+z)) ?_ ?_
    · intro z hz
      obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hz
      refine ⟨sum_frequent hα hβ h₁, sum_frequent hα hβ h₂, ?_⟩
      dsimp only
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    · exact fun _ _ _ _ he ↦ add_left_cancel (Prod.mk.inj he).1
  have hP : (P.card : ℝ) ≤ popL W * S.card / 32 :=
    frequent_bound C _ S hN hW hC hs
  have hpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
  apply le_of_mul_le_mul_left _ (half_pos hpos)
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hin)) (half_pos hpos).le
    _ ≤ (P.card : ℝ)^2 := frequent_cost P _ _
    _ ≤ (popL W * S.card / 32)^2 := pow_le_pow_left₀ (by positivity) hP _
    _ ≤ _ := by nlinarith only [sq_nonneg (popL W * S.card)]

end
end ExplicitRIP.Slope.Popular
