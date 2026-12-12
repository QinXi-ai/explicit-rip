import SlopeRatioSets

/-!
# Averaging collisions over all slopes

Two distinct points collide for at most one slope. Cauchy–Schwarz
on each image then gives a large sumset without choosing a slope
of minimum energy.
-/

open Finset
open scoped Pointwise

namespace ExplicitRIP.Slope.Ratio
noncomputable section

section Collisions
variable {α β : Type} [DecidableEq β]

private def collisions (A : Finset α) (f : α → β) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, if f q = f p then 1 else 0

private lemma collisions_nonneg (A : Finset α) (f : α → β) :
    0 ≤ collisions A f := by
  unfold collisions
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split <;> norm_num

/-- Cauchy–Schwarz on the sizes of the fibers of f. -/
private lemma collisions_lower (A : Finset α) (V : Finset β) (f : α → β)
    (h : ∀ p ∈ A, f p ∈ V) :
    (A.card : ℝ)^2 ≤ (V.card : ℝ) * collisions A f := by
  let c (v : β) := ((A.filter (fun p ↦ f p = v)).card : ℝ)
  have hc : ∑ v ∈ V, c v = A.card := by
    have he := card_eq_sum_card_fiberwise (s := A) (t := V) (f := f) (fun _ hp ↦ h _ hp)
    unfold c
    exact_mod_cast he.symm
  have hc₂ : ∑ v ∈ V, (c v)^2 = collisions A f := by
    calc
      _ = ∑ p ∈ A, c (f p) := by
        rw [← sum_fiberwise_of_maps_to h (fun p ↦ c (f p))]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [sum_congr rfl (g := fun _ ↦ c v) (fun p hp ↦ congrArg c (mem_filter.mp hp).2),
          sum_const, nsmul_eq_mul, sq]
      _ = collisions A f := by
        unfold collisions
        simp only [sum_boole, c]
  have hcs := sum_mul_sq_le_sq_mul_sq V (fun _ ↦ (1 : ℝ)) c
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc, hc₂] using hcs

end Collisions

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]

private def projection (z : F) (p : F × F) := p.1 + z * p.2

/-- For an off-diagonal pair, equality at two slopes forces the slopes
to coincide. Diagonal pairs can contribute at every slope. -/
private lemma pair_slopes (p q : F × F) :
    (∑ z, if projection z q = projection z p then (1 : ℝ) else 0) ≤
      (if q = p then (Fintype.card F : ℝ) else 0) + 1 := by
  by_cases he : q = p
  · simp [he]
  rw [ite_eq_right he, zero_add, sum_boole]
  norm_cast
  apply card_le_one.mpr
  intro z hz w hw
  have hz' : q.1 + z*q.2 = p.1 + z*p.2 := (mem_filter.mp hz).2
  have hw' : q.1 + w*q.2 = p.1 + w*p.2 := (mem_filter.mp hw).2
  have hne : q.2 ≠ p.2 := by
    intro h
    rw [h] at hz'
    exact he (Prod.ext (add_right_cancel hz') h)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_sub, mul_sub]
  linear_combination hz' - hw'

private lemma collisions_upper (A : Finset (F × F)) :
    ∑ z : F, collisions A (projection z) ≤
      (A.card : ℝ) * ((Fintype.card F : ℝ) + A.card) := by
  unfold collisions
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp ↦ ?_
  rw [sum_comm]
  have h := sum_le_sum (s := A) (fun q _ ↦ pair_slopes p q)
  rwa [sum_add_distrib, sum_ite_eq' _ p (fun _ ↦ (Fintype.card F : ℝ)),
    ite_eq_left hp, sum_const, nsmul_eq_mul, mul_one] at h

/-- Some slope has more than M sums whenever 2M is strictly smaller
than both the number of ordered pairs and the size of the field. -/
theorem exists_large_sum (S : Finset F) (M : ℝ) (hM : 0 ≤ M)
    (hS : 2 * M < (S.card : ℝ)^2) (hF : 2 * M < (Fintype.card F : ℝ)) :
    ∃ z : F, M < ((S + dilate z S).card : ℝ) := by
  by_contra! hsmall
  let A := S ×ˢ S
  have ha : 2 * M < (A.card : ℝ) := by
    simpa only [A, card_product, Nat.cast_mul, sq] using hS
  have ha' : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) ha
  have hf' : 0 < (Fintype.card F : ℝ) := lt_of_le_of_lt (by positivity) hF
  have hbound (z : F) : (A.card : ℝ)^2 ≤ M * collisions A (projection z) := by
    have hm : ∀ p ∈ A, projection z p ∈ S + dilate z S := by
      intro p hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp
      exact add_mem_add hx (mem_dilate hy)
    exact (collisions_lower A _ (projection z) hm).trans
      (mul_le_mul_of_nonneg_right (hsmall z) (collisions_nonneg _ _))
  have hsum := sum_le_sum (s := (univ : Finset F)) (fun z _ ↦ hbound z)
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_sum] at hsum
  have hupper := hsum.trans (mul_le_mul_of_nonneg_left (collisions_upper A) hM)
  have hlt : M * ((Fintype.card F : ℝ) + A.card) < (Fintype.card F : ℝ) * A.card := by
    linarith only [mul_lt_mul_of_pos_right ha hf', mul_lt_mul_of_pos_right hF ha']
  linarith only [hupper, mul_lt_mul_of_pos_right hlt ha']

end
end ExplicitRIP.Slope.Ratio

#print axioms ExplicitRIP.Slope.Ratio.exists_large_sum
