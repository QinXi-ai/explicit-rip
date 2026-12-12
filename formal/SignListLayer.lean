import SignListTests
import WalshEnergy

/-!
# From signed supports to arbitrary vectors

Use the one-sided layer estimate on the dual test vector. Its signs
are real, so the same stack can then act on the real and imaginary
parts of every complex vector.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {X Y : Type} [Fintype X] [Nonempty X]

private lemma signed_layer (b : X → ℝ) {A : ℝ}
    (ht : ∀ S : Finset X, S.Nonempty → ∀ s : X → Bool,
      (∑ x ∈ S, sign (s x) * b x)^2 ≤ A * S.card) :
    ∑ x, b x ^ 2 ≤ loss (Fintype.card X) * A := by
  let a (x : X) := |b x|
  let m := ∑ x, b x^2
  let L := loss (Fintype.card X)
  have hL : 0 < L := loss_pos Fintype.card_pos
  have hm : 0 ≤ m := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : (1 + log (univ : Finset X).card) * (m/L) ≤ ∑ x, a x ^ 2 := by
    simp only [a, sq_abs, card_univ]
    exact (mul_div_cancel₀ m hL.ne').le
  obtain ⟨S,_,hS,hgain⟩ := Walsh.layer univ a (fun _ ↦ abs_nonneg _) (m/L)
    (div_nonneg hm hL.le) univ_nonempty hsum
  let s (x : X) := decide (0 ≤ b x)
  have hs (x : X) : sign (s x) * b x = a x := by
    by_cases hx : 0 ≤ b x
    · simp [s,sign,a,hx,abs_of_nonneg hx]
    · simp [s,sign,a,hx,abs_of_neg (lt_of_not_ge hx)]
  have hflat := ht S hS s
  simp only [hs] at hflat
  have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  change m ≤ L * A
  rw [mul_comm, ← div_le_iff₀ hL]
  apply le_of_mul_le_mul_left _ hc
  exact (hgain.trans hflat).trans_eq (mul_comm _ _)

variable {M : X → Y → ℝ} {A : ℝ} {K : ℕ}

omit [Fintype X] [Nonempty X] in
lemma stack_pair (M : X → Y → ℝ) (S : Finset X) (D : Finset Y) (f : X → ℝ) (g : Y → ℝ) :
    (∑ x ∈ S, f x * ∑ y ∈ D, M x y * g y) =
      ∑ y ∈ D, (∑ x ∈ S, f x * M x y) * g y := by
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem SignedTests.dual_real (h : SignedTests M K A) (D : Finset Y) (hD : D.card ≤ K)
    (g : Y → ℝ) :
    ∑ x, (∑ y ∈ D, M x y * g y)^2 ≤
      loss (Fintype.card X) * A * ∑ y ∈ D, g y ^ 2 := by
  rw [mul_assoc]
  apply signed_layer
  intro S hS s
  rw [stack_pair]
  refine (sum_mul_sq_le_sq_mul_sq D _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (h D hD S hS s)
    (sum_nonneg (fun _ _ ↦ sq_nonneg _))).trans_eq (mul_right_comm _ _ _)

theorem SignedTests.real (h : SignedTests M K A) (D : Finset Y) (hD : D.card ≤ K)
    (f : X → ℝ) :
    ∑ y ∈ D, (∑ x, f x * M x y)^2 ≤
      loss (Fintype.card X) * A * ∑ x, f x ^ 2 := by
  let g (y : Y) := ∑ x, f x * M x y
  let m := ∑ y ∈ D, g y^2
  let C := loss (Fintype.card X) * A
  have hp : (∑ x, f x * ∑ y ∈ D, M x y * g y) = m := by
    rw [stack_pair]
    simp only [m,g,sq]
  have hc := sum_mul_sq_le_sq_mul_sq univ f (fun x ↦ ∑ y ∈ D, M x y * g y)
  rw [hp] at hc
  have hs : m^2 ≤ (∑ x, f x^2) * (C*m) := hc.trans
    (mul_le_mul_of_nonneg_left (h.dual_real D hD g) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  by_cases hm : 0 < m
  · apply le_of_mul_le_mul_right _ hm
    change m*m ≤ C * _ * m
    exact (show m*m = m^2 from (sq _).symm).trans_le (hs.trans_eq (by ring))
  have ha : 0 ≤ A := by
    obtain ⟨x⟩ := ‹Nonempty X›
    have hh := h D hD {x} (singleton_nonempty _) (fun _ ↦ true)
    simpa only [card_singleton,Nat.cast_one,mul_one] using
      (sum_nonneg (fun _ _ ↦ sq_nonneg _)).trans hh
  exact (le_of_not_gt hm).trans (mul_nonneg
    (mul_nonneg (loss_pos Fintype.card_pos).le ha) (sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma norm_parts (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

theorem SignedTests.complex (h : SignedTests M K A) (D : Finset Y) (hD : D.card ≤ K)
    (f : X → ℂ) :
    ∑ y ∈ D, ‖∑ x, f x * (M x y : ℂ)‖^2 ≤
      loss (Fintype.card X) * A * ∑ x, ‖f x‖^2 := by
  simp only [norm_parts, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, sum_add_distrib, mul_add]
  exact add_le_add (h.real D hD (fun x ↦ (f x).re)) (h.real D hD (fun x ↦ (f x).im))

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.SignedTests.real
#print axioms ExplicitRIP.SignList.SignedTests.complex

