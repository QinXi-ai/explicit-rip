import SignTestGramNorm
import SignTestNet

/-! # Extending the Gram test from the lattice net to arbitrary real vectors

Polarization at the vectors 16(x-y) ± (x+y) avoids spectral decomposition.
For a net approximation their combined squared norm is at most 16.
-/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {ι N : Type} [Fintype ι] [Fintype N]

private lemma square_diff (x y : ι → ℝ) :
    (∑ i, (17*x i + -15*y i)^2) - (∑ i, (15*x i + -17*y i)^2) =
    64*((∑ i, x i^2) - ∑ i, y i^2) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

private lemma gram_diff (Z : N → ι → ℝ) (x y : ι → ℝ) :
    gram Z (fun i ↦ 17*x i + -15*y i) - gram Z (fun i ↦ 15*x i + -17*y i) =
      64*(gram Z x - gram Z y) := by
  simp only [gram, mv_linear]
  linarith only [square_diff x y, square_diff (mv Z x) (mv Z y)]

private lemma square_sum_bound (x y : ι → ℝ) (hx : ∑ i, x i^2 ≤ 1) (hy : ∑ i, y i^2 ≤ 1)
    (hxy : ∑ i, (x i - y i)^2 ≤ (1/8 : ℝ)^2) :
    (∑ i, (17*x i + -15*y i)^2) + (∑ i, (15*x i + -17*y i)^2) ≤ 16 := by
  have he : (∑ i, (17*x i + -15*y i)^2) + (∑ i, (15*x i + -17*y i)^2) =
      510*(∑ i, (x i - y i)^2) + 4*((∑ i, x i^2) + ∑ i, y i^2) := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  linarith only [he, hx, hy, hxy]

private lemma gram_approx (Z : N → ι → ℝ) (x y : ι → ℝ)
    (hx : ∑ i, x i^2 ≤ 1) (hy : ∑ i, y i^2 ≤ 1)
    (hxy : ∑ i, (x i - y i)^2 ≤ (1/8 : ℝ)^2) :
    |gram Z x - gram Z y| ≤ gramNorm Z / 4 := by
  let p := fun i ↦ 17*x i + -15*y i
  let q := fun i ↦ 15*x i + -17*y i
  have h : |gram Z p - gram Z q| ≤ gramNorm Z * 16 := by
    refine (abs_sub _ _).trans ((add_le_add (gram_le_norm Z p) (gram_le_norm Z q)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (square_sum_bound x y hx hy hxy) (gramNorm_nonneg Z)
  unfold p q at h
  rw [gram_diff, abs_mul, abs_of_pos (show (0 : ℝ) < 64 by norm_num)] at h
  linarith only [h]

variable [DecidableEq ι]

theorem gram_net_bound {Z : N → ι → ℝ} {t : ℝ} (h : GramTests (net ι) t Z) :
    gramNorm Z ≤ 4/3*t := by
  have ha : gramNorm Z ≤ gramNorm Z / 4 + t := by
    refine csSup_le (gramValues_nonempty Z) fun a ha ↦ ?_
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, hxy⟩ := net_approx hx
    have hd := gram_approx Z x y hx (net_sq hy) hxy
    have he := abs_sub_le (gram Z x) (gram Z y) 0
    rw [sub_zero, sub_zero] at he
    exact he.trans (add_le_add hd (h y hy))
  linarith only [ha]

theorem gram_all {Z : N → ι → ℝ} {t : ℝ} (h : GramTests (net ι) t Z) (x : ι → ℝ) :
    |gram Z x| ≤ 4/3*t * ∑ i, x i^2 :=
  (gram_le_norm Z x).trans
    (mul_le_mul_of_nonneg_right (gram_net_bound h) (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem bounded_of_gram {Z : N → ι → ℝ} {t : ℝ} (ht : t ≤ 1)
    (h : GramTests (net ι) t Z) : Bounded Z := by
  intro x
  have hu := (le_abs_self _).trans (gram_all h x)
  unfold gram at hu
  have hx : 0 ≤ ∑ i, x i^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith only [hu, hx, mul_le_mul_of_nonneg_right ht hx]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.gram_all
#print axioms ExplicitRIP.SignTest.bounded_of_gram
