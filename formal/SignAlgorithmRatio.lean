import SignAlgorithmWalsh

/-!
# A rational objective equivalent to all the signed-support tests

The output list of length at most K is optimized exactly by counting
at most K² integer levels. The empty support gets objective zero.
-/

open Finset Real ExplicitRIP.SignTest ExplicitRIP.SignList

namespace ExplicitRIP.SignAlgorithm

variable {X I : Type} [Fintype X] [Fintype I] {n : ℕ}

def supportRatio (W : X → X → ℤ) (σ : I × X → Bool) (S : Finset X) (s : X → Bool) : ℚ :=
  (topSum univ (squareScore W σ S s) (Fintype.card X) (S.card^2) : ℚ) /
    ((Fintype.card X : ℚ) * S.card)

variable [DecidableEq X]

/-- The only inputs to this function are integer Walsh entries and sign bits. -/
def worstRatio (W : X → X → ℤ) (σ : I × X → Bool) : ℚ :=
  univ.sup' univ_nonempty (fun t : Finset X × (X → Bool) ↦ supportRatio W σ t.1 t.2)

variable (e : X ≃ (Fin n → Bool)) (σ : I × X → Bool) (S : Finset X) (s : X → Bool)

omit [DecidableEq X] in
lemma supportRatio_iff {A : ℝ} (hA : 0 ≤ A) :
    (supportRatio (walshInt e) σ S s : ℝ) ≤ A ↔
      ∀ D : Finset (I × X), D.card ≤ Fintype.card X → S.Nonempty →
        (∑ y ∈ D, (∑ x ∈ S, sign (s x) * entry (walsh e) σ x y)^2) ≤ A * S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp [supportRatio,hA]
  let f := squareScore (walshInt e) σ S s
  have hd : ∀ y ∈ (univ : Finset (I × X)), f y ≤ S.card^2 := fun y _ ↦ squareScore_le _ _ _ _ _
  have hs' : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hx : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr
    ((card_pos.mpr hs).trans_le (card_le_univ _))
  have he (D : Finset (I × X)) :
      (↑(∑ y ∈ D, f y) : ℝ) =
        (Fintype.card X : ℝ) * ∑ y ∈ D, (∑ x ∈ S, sign (s x) * entry (walsh e) σ x y)^2 := by
    simp only [f,Nat.cast_sum,squareScore_cast,mul_sum]
  rw [supportRatio,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast,
    Rat.cast_natCast,div_le_iff₀ (mul_pos hx hs'),mul_left_comm A]
  constructor
  · intro h D hc _
    apply (mul_le_mul_iff_right₀ hx).mp
    rw [← he]
    exact (Nat.cast_le.mpr (le_topSum hd (subset_univ _) hc)).trans h
  · intro h
    obtain ⟨D,_,hc,heq⟩ := topSum_attained univ f (Fintype.card X) (S.card^2) hd
    rw [← heq,he]
    exact mul_le_mul_of_nonneg_left (h D hc hs) hx.le

theorem worstRatio_iff {A : ℝ} (hA : 0 ≤ A) :
    (worstRatio (walshInt e) σ : ℝ) ≤ A ↔
      SignedTests (entry (walsh e) σ) (Fintype.card X) A := by
  constructor
  · intro h D hd S hs s
    have ht : supportRatio (walshInt e) σ S s ≤ worstRatio (walshInt e) σ :=
      le_sup' (fun t : Finset X × (X → Bool) ↦ supportRatio (walshInt e) σ t.1 t.2)
        (mem_univ (S,s))
    exact (supportRatio_iff e σ S s hA).mp ((Rat.cast_le.mpr ht).trans h) D hd hs
  · intro h
    obtain ⟨t,_,he⟩ := exists_mem_eq_sup' univ_nonempty
      (fun t : Finset X × (X → Bool) ↦ supportRatio (walshInt e) σ t.1 t.2)
    rw [worstRatio,he]
    exact (supportRatio_iff e σ t.1 t.2 hA).mpr (fun D hd hs ↦ h D hd t.1 hs t.2)

end ExplicitRIP.SignAlgorithm

#print axioms ExplicitRIP.SignAlgorithm.supportRatio_iff
#print axioms ExplicitRIP.SignAlgorithm.worstRatio_iff

