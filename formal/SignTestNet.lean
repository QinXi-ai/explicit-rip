import SignTestLattice

/-! # Rounding the Euclidean unit ball towards the origin -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

variable {R : Type} [Fintype R] [DecidableEq R]

/-- The integer coordinate window omits no point satisfying the quadratic bound. -/
lemma mem_lattice {z : R → ℤ} :
    z ∈ lattice R ↔ ∑ i, (z i : ℝ)^2 ≤ 64 * Fintype.card R := by
  rw [lattice, mem_filter, and_iff_right_iff_imp]
  intro h
  refine Fintype.mem_piFinset.mpr fun i ↦ ?_
  have hs : (1 : ℝ) ≤ Fintype.card R := by
    have : Nonempty R := ⟨i⟩
    exact_mod_cast Fintype.card_pos (α := R)
  have hz : (z i : ℝ)^2 ≤ (8 * (Fintype.card R : ℝ))^2 := by
    refine (single_le_sum (f := fun i ↦ (z i : ℝ)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans
      (h.trans ?_)
    nlinarith only [hs]
  rw [sq_le_sq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 * (Fintype.card R : ℝ)),
    abs_le] at hz
  rw [mem_window]
  exact_mod_cast hz

def scale (R : Type) [Fintype R] : ℝ := 8 * √(Fintype.card R : ℝ)

lemma scale_sq (R : Type) [Fintype R] : scale R ^ 2 = 64 * Fintype.card R := by
  rw [scale, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  norm_num

/-- A finite 1/8-net inside the real closed unit ball. -/
def net (R : Type) [Fintype R] [DecidableEq R] : Finset (R → ℝ) :=
  (lattice R).image (fun z i ↦ (z i : ℝ) / scale R)

theorem net_card (R : Type) [Fintype R] [DecidableEq R] :
    ((net R).card : ℝ) ≤ exp (65 * Fintype.card R) :=
  (Nat.cast_le.mpr card_image_le).trans (lattice_card R)

theorem net_sq {x : R → ℝ} (hx : x ∈ net R) : ∑ i, x i ^ 2 ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  simp only [div_pow, scale_sq]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ (mem_lattice.mp hz) (by positivity)

private def toward (a : ℝ) : ℤ :=
  if 0 ≤ a then (⌊a⌋₊ : ℤ) else -(⌊-a⌋₊ : ℤ)

private lemma toward_props (a : ℝ) :
    (toward a : ℝ)^2 ≤ a^2 ∧ (a - (toward a : ℝ))^2 ≤ 1 := by
  unfold toward
  split
  next ha =>
    push_cast
    have h := Nat.floor_le ha
    have h' := Nat.lt_floor_add_one a
    exact ⟨pow_le_pow_left₀ (Nat.cast_nonneg _) h _, by
      simpa using sq_le_sq' (show -(1 : ℝ) ≤ a - ⌊a⌋₊ by linarith only [h])
        (by linarith only [h'])⟩
  next ha =>
    push_cast
    have h := Nat.floor_le (show 0 ≤ -a by linarith only [ha])
    have h' := Nat.lt_floor_add_one (-a)
    exact ⟨by simpa using pow_le_pow_left₀ (Nat.cast_nonneg _) h 2, by
      simpa using sq_le_sq' (show -(1 : ℝ) ≤ a - -((⌊-a⌋₊ : ℕ) : ℝ) by linarith only [h'])
        (by linarith only [h])⟩

theorem net_approx {x : R → ℝ} (hx : ∑ k, x k ^ 2 ≤ 1) :
    ∃ y ∈ net R, ∑ k, (x k - y k)^2 ≤ (1 / 8 : ℝ)^2 := by
  let z : R → ℤ := fun i ↦ toward (scale R * x i)
  have hz : z ∈ lattice R := by
    rw [mem_lattice, ← scale_sq]
    refine (sum_le_sum (s := univ) (fun i _ ↦ (toward_props (scale R * x i)).1)).trans ?_
    simp only [mul_pow, ← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) hx
  refine ⟨_, mem_image_of_mem _ hz, ?_⟩
  cases isEmpty_or_nonempty R with
  | inl h => simp
  | inr h =>
    have hs : 0 < scale R := by unfold scale; positivity
    have he (i : R) : (x i - (z i : ℝ)/scale R)^2 * scale R ^ 2 =
        (scale R*x i - (z i : ℝ))^2 := by
      rw [← mul_pow, sub_mul, div_mul_cancel₀ _ hs.ne', mul_comm]
    apply le_of_mul_le_mul_right _ (pow_pos hs 2)
    rw [sum_mul]
    simp_rw [he]
    refine (sum_le_sum (s := univ) (fun i _ ↦ (toward_props (scale R * x i)).2)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, scale_sq]
    exact le_of_eq (by ring)

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.net_card
#print axioms ExplicitRIP.SignTest.net_sq
#print axioms ExplicitRIP.SignTest.net_approx
