import SignListStack

/-! # Simultaneous signed-support tests for one fixed array of diagonal signs -/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {I X Y : Type} [Fintype X] [DecidableEq X]

/-- Signed-support test for unnormalized entries 0 and ±1. -/
def SignedTests (M : X → Y → ℝ) (K : ℕ) (A : ℝ) : Prop :=
  ∀ D : Finset Y, D.card ≤ K → ∀ S : Finset X, S.Nonempty → ∀ s : X → Bool,
    (∑ y ∈ D, (∑ x ∈ S, sign (s x) * M x y)^2) ≤ A * S.card

def supportVector (S : Finset X) (b : S → Bool) (x : X) :=
  if hx : x ∈ S then sign (b ⟨x,hx⟩) else 0

omit [Fintype X] in
lemma supportVector_sq (S : Finset X) (b : S → Bool) (x : X) :
    supportVector S b x ^ 2 = if x ∈ S then 1 else 0 := by
  unfold supportVector
  by_cases h : x ∈ S
  · rw [dite_eq_left h, ite_eq_left h]
    cases b ⟨x,h⟩ <;> norm_num [sign]
  · simp [h]

lemma supportVector_energy (S : Finset X) (b : S → Bool) :
    (∑ x, supportVector S b x ^ 2) = S.card := by
  simp only [supportVector_sq, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul, mul_one]

variable [Fintype I] [DecidableEq I] {W : X → X → ℝ}

lemma score_support (W : X → X → ℝ) (S : Finset X) (s : X → Bool) (σ : I × X → Bool)
    (q : I × X) :
    score (row W (supportVector S (fun x ↦ s x.1)) q) σ =
      ∑ x ∈ S, sign (s x) * entry W σ x q := by
  rw [score_row]
  have he (x : X) : supportVector S (fun x ↦ s x.1) x * entry W σ x q =
      if x ∈ S then sign (s x) * entry W σ x q else 0 := by
    by_cases h : x ∈ S <;> simp [supportVector, h]
  simp only [he, ← sum_filter, filter_mem_eq_inter, univ_inter]

variable [Nonempty X]

/-- One array passes every test, for every total list of size at most K.
The number of matrices I need only be at most K. -/
theorem FlatOrthogonal.signed_tests (hW : FlatOrthogonal W)
    (hI : Fintype.card I ≤ Fintype.card X) :
    ∃ σ : I × X → Bool, SignedTests (entry W σ) (Fintype.card X)
      (121 * loss (Fintype.card X)) := by
  let K := Fintype.card X
  have hK : 0 < K := Fintype.card_pos
  have ha := loss_pos hK
  rcases isEmpty_or_nonempty I with h | h
  · refine ⟨fun _ ↦ false, fun D _ S _ s ↦ ?_⟩
    rw [show D = ∅ from Subsingleton.elim _ _, sum_empty]
    change 0 ≤ 121 * loss K * _
    positivity
  have hY : Fintype.card (I × X) ≤ K^2 := by
    rw [Fintype.card_prod, sq]
    exact Nat.mul_le_mul_right _ hI
  let A (S : Finset X) (b : S → Bool) := row (I := I) W (supportVector S b)
  let bad (S : Finset X) (b : S → Bool) (σ : I × X → Bool) :=
    11 * √((S.card : ℝ) * loss K) < maxNorm (A S b) K σ
  have htest (S : Finset X) (hS : S.Nonempty) (b : S → Bool) :
      avg (fun σ ↦ if bad S b σ then (1 : ℝ) else 0) ≤
      exp (-8 * (S.card : ℝ) * loss K) := by
    have hs (x : X) : supportVector S b x^2 ≤ 1 := by
      rw [supportVector_sq]
      split <;> norm_num
    exact maximum_tail (hW.dual hs)
      (fun q ↦ (hW.row_energy _ q).trans_le (supportVector_energy S b).le)
      hK hY (Nat.cast_pos.mpr hS.card_pos)
  obtain ⟨σ,hσ⟩ := simultaneous bad htest
  refine ⟨σ,fun D hD S hS s ↦ ?_⟩
  let b : S → Bool := fun x ↦ s x.1
  have hnorm : maxNorm (A S b) K σ ≤ 11 * √((S.card : ℝ) * loss K) :=
    le_of_not_gt (hσ S hS b)
  have hh := ((maxNorm_spec (A S b) K σ).2 D hD).trans
    (pow_le_pow_left₀ (maxNorm_nonneg _ _ _) hnorm 2)
  rw [mul_pow, sq_sqrt (by positivity)] at hh
  simp only [energy, A, b, score_support] at hh
  exact hh.trans_eq (by unfold K; ring)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.signed_tests

