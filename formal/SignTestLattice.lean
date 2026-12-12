import SignTestFrameBase

/-! # Gaussian counting for the finite integer lattice -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

def window : ℕ → Finset ℤ
  | 0 => {0}
  | d + 1 => insert ((d : ℤ) + 1) (insert (-((d : ℤ) + 1)) (window d))

lemma mem_window (d : ℕ) (z : ℤ) :
    z ∈ window d ↔ -(d : ℤ) ≤ z ∧ z ≤ d := by
  induction d with
  | zero => simp [window]; omega
  | succ d ih =>
    rw [window, mem_insert, mem_insert, ih]
    omega

private lemma exp_one_lower : (17 : ℝ)/7 ≤ exp 1 := by
  have h : exp 1 = exp (1/4)^4 := by
    rw [← exp_natCast_mul]
    norm_num
  rw [h]
  refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (add_one_le_exp ((1 : ℝ)/4)) 4)
  norm_num

private lemma geometric (d : ℕ) :
    ∑ k ∈ range d, exp (-((k : ℝ) + 1)) ≤ 5/7 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [sum_range_succ']
    have he (k : ℕ) : exp (-(((k+1 : ℕ) : ℝ) + 1)) = exp (-1) * exp (-((k : ℝ)+1)) := by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [← mul_sum, Nat.cast_zero, zero_add, ← mul_add_one, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith only [ih, exp_one_lower]

private lemma gaussian_aux (d : ℕ) :
    ∑ z ∈ window d, exp (-((z : ℝ)^2)) ≤ 1 + 2 * ∑ k ∈ range d, exp (-((k : ℝ)+1)) := by
  induction d with
  | zero => simp [window]
  | succ d ih =>
    have hn : -((d : ℤ) + 1) ∉ window d := by rw [mem_window]; omega
    have hp : ((d : ℤ) + 1) ∉ insert (-((d : ℤ)+1)) (window d) := by
      rw [mem_insert, mem_window]; omega
    rw [window, sum_insert hp, sum_insert hn, sum_range_succ]
    push_cast
    rw [neg_sq]
    have h : exp (-((d : ℝ) + 1)^2) ≤ exp (-((d : ℝ)+1)) := by
      rw [exp_le_exp]
      nlinarith only [Nat.cast_nonneg (α := ℝ) d]
    linarith only [ih, h]

lemma gaussian_window (d : ℕ) : ∑ z ∈ window d, exp (-((z : ℝ)^2)) ≤ exp 1 := by
  linarith only [gaussian_aux d, geometric d, exp_one_lower]

variable (R : Type) [Fintype R] [DecidableEq R]

/-- The box cut is redundant on the lattice ball, and allows a finite product sum. -/
def lattice : Finset (R → ℤ) :=
  (Fintype.piFinset (fun _ : R ↦ window (8 * Fintype.card R))).filter
    (fun z ↦ ∑ i, (z i : ℝ)^2 ≤ 64 * Fintype.card R)

/-- The number of possible integer vectors before normalization. -/
theorem lattice_card : ((lattice R).card : ℝ) ≤ exp (65 * Fintype.card R) := by
  let D := window (8 * Fintype.card R)
  let W := Fintype.piFinset (fun _ : R ↦ D)
  let g (z : R → ℤ) := exp (-(∑ i, (z i : ℝ)^2))
  have hbox : ∑ z ∈ W, g z ≤ exp (Fintype.card R) := by
    have he (z : R → ℤ) : g z = ∏ i, exp (-((z i : ℝ)^2)) := by
      unfold g
      rw [← sum_neg_distrib, exp_sum]
    simp_rw [he]
    rw [← prod_univ_sum (fun _ : R ↦ D) (fun _ z ↦ exp (-((z : ℝ)^2))),
      prod_const, card_univ]
    have h := pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ (exp_pos _).le))
      (gaussian_window (8 * Fintype.card R)) (Fintype.card R)
    rwa [← exp_natCast_mul, mul_one] at h
  have hpartial : ∑ z ∈ lattice R, g z ≤ exp (Fintype.card R) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ (exp_pos _).le)).trans hbox
  calc
    ((lattice R).card : ℝ) = ∑ _ ∈ lattice R, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ lattice R, exp (64 * Fintype.card R) * g z := by
      refine sum_le_sum fun z hz ↦ ?_
      unfold g
      rw [← exp_add, one_le_exp_iff]
      have h : ∑ i, (z i : ℝ)^2 ≤ 64 * Fintype.card R := (mem_filter.mp hz).2
      linarith only [h]
    _ ≤ exp (64 * Fintype.card R) * exp (Fintype.card R) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hpartial (exp_pos _).le
    _ = exp (65 * Fintype.card R) := by rw [← exp_add]; congr 1; ring

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.gaussian_window
#print axioms ExplicitRIP.SignTest.lattice_card
