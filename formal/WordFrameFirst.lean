import SignAlgorithmFrame

/-! # A minimax choice of the entire first sign table by finite integer tests -/

open Finset Real ExplicitRIP.SignTest ExplicitRIP.SignList ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded.FrameSearch

variable {A X : Type} {n : ℕ}

abbrev Trial (A X : Type) := Finset (A × X) × Finset X × (X → Bool)

def den (c : Trial A X) : ℕ := c.2.1.card + if c.2.1.card = 0 then 1 else 0

lemma den_pos (c : Trial A X) : 0 < den c := by unfold den; split <;> omega

variable [Fintype X] (e : X ≃ (Fin n → Bool))

def num (σ : A × X → Bool) (c : Trial A X) : ℕ :=
  if c.1.card ≤ Fintype.card X then
    ∑ y ∈ c.1, squareScore (walshInt e) σ c.2.1 c.2.2 y
  else 0

def best (σ : A × X → Bool) : Prop :=
  ∀ (τ : A × X → Bool) (c : Trial A X), ∃ d : Trial A X,
    num e σ c * den d ≤ num e τ d * den c

noncomputable def rate (σ : A × X → Bool) (c : Trial A X) : ℝ :=
  (num e σ c : ℝ) / den c

lemma rate_le (σ τ : A × X → Bool) (c d : Trial A X) :
    rate e σ c ≤ rate e τ d ↔ num e σ c * den d ≤ num e τ d * den c := by
  rw [rate,rate,div_le_div_iff₀ (Nat.cast_pos.mpr (den_pos c)) (Nat.cast_pos.mpr (den_pos d))]
  norm_cast

theorem exists_best [Fintype A] : ∃ σ : A × X → Bool, best e σ := by
  classical
  let peak (σ : A × X → Bool) := univ.sup' univ_nonempty (rate e σ)
  obtain ⟨σ,_,hσ⟩ := univ.exists_min_image peak univ_nonempty
  refine ⟨σ,fun τ c ↦ ?_⟩
  obtain ⟨d,_,hd⟩ := exists_mem_eq_sup' univ_nonempty (rate e τ)
  exact ⟨d,(rate_le e σ τ c d).mp
    ((le_sup' (rate e σ) (mem_univ c)).trans ((hσ τ (mem_univ τ)).trans_eq hd))⟩

lemma num_eq (σ : A × X → Bool) (c : Trial A X) (h : c.1.card ≤ Fintype.card X) :
    (num e σ c : ℝ) = Fintype.card X * ∑ y ∈ c.1,
      (∑ x ∈ c.2.1, sign (c.2.2 x) * entry (walsh e) σ x y)^2 := by
  simp only [num,ite_eq_left h,Nat.cast_sum,squareScore_cast,mul_sum]

variable [Nonempty X] [Fintype A] [DecidableEq X] [DecidableEq A]

theorem best_total {σ : A × X → Bool} (hs : best e σ)
    (hA : Fintype.card A ≤ Fintype.card X) :
    TotalList (entry (walsh e) σ) := by
  let K := Fintype.card X
  let B := 121 * loss K
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 ≤ B := mul_nonneg (by norm_num) (loss_pos Fintype.card_pos).le
  obtain ⟨τ,hτ⟩ := (walsh_flat e).signed_tests hA
  have hrate (d : Trial A X) : rate e τ d ≤ (K : ℝ) * B := by
    rw [rate,div_le_iff₀ (Nat.cast_pos.mpr (den_pos d)), mul_assoc]
    by_cases hd : d.1.card ≤ Fintype.card X
    · rw [num_eq _ _ _ hd]
      apply mul_le_mul_of_nonneg_left _ hk.le
      rcases d.2.1.eq_empty_or_nonempty with h|h
      · simp only [h,sum_empty,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
          sum_const_zero]
        exact mul_nonneg hb (Nat.cast_nonneg _)
      · simpa only [den,ite_eq_right h.card_pos.ne',add_zero] using hτ d.1 hd d.2.1 h d.2.2
    · simp only [num,ite_eq_right hd,Nat.cast_zero]
      exact mul_nonneg hk.le (mul_nonneg hb (Nat.cast_nonneg _))
  apply SignedTests.total
  intro D hD S hS s
  let c : Trial A X := (D,S,s)
  obtain ⟨d,hd⟩ := hs τ c
  have hr := ((rate_le e σ τ c d).mpr hd).trans (hrate d)
  rw [rate,div_le_iff₀ (Nat.cast_pos.mpr (den_pos c)), num_eq _ _ _ hD,mul_assoc] at hr
  simpa only [den,c,ite_eq_right hS.card_pos.ne',add_zero] using (mul_le_mul_iff_right₀ hk).mp hr

end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.exists_best
#print axioms ExplicitRIP.Bounded.FrameSearch.best_total
