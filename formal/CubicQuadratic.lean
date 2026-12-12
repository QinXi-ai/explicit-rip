import CubicPolar

/-!
# Differencing binary phases

The square of the unnormalized sum is the sum over directions of
the first-difference sums. For a quadratic phase the latter vanish
outside the right radical. For a cubic phase they are quadratic sums
with the polar forms supplied by the third-difference identity.
-/

open Module Finset Real ExplicitRIP.Walsh

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2

private lemma bits : ∀ b : k, b = 0 ∨ b = 1 := by decide

private lemma phase_add (a b : k) :
    (-1 : ℝ) ^ (a+b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have h : (1 : k) + 1 = 0 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp [h, ZMod.val_one]

private lemma phase_flip (a b : k) (h : a + b ≠ 0) :
    (-1 : ℝ) ^ a.val = -((-1 : ℝ) ^ b.val) := by
  have h11 : (1 : k) + 1 = 0 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp [h11, ZMod.val_one] at h ⊢

section Quadratic
variable {V : Type} [AddCommGroup V] [Module k V] [Fintype V]

private lemma shift_phase (W : Submodule k V) (f : V → k) (x₀ : V) {u : V} (hu : u ∈ W) :
    (∑ x ∈ pts W, (-1 : ℝ) ^ (f (x₀+x+u)).val) =
      ∑ x ∈ pts W, (-1 : ℝ) ^ (f (x₀+x)).val := by
  refine sum_bijective (Equiv.addRight u) (Equiv.addRight u).bijective ?_ ?_
  · intro x
    simp only [mem_pts, Equiv.coe_addRight]
    exact (W.add_mem_iff_left hu).symm
  · intro x _
    rw [add_assoc, Equiv.coe_addRight]

/-- The unnormalized autocorrelation identity for binary phases. -/
theorem square_phase_sum (W : Submodule k V) (f : V → k) (x₀ : V) :
    |∑ x ∈ pts W, (-1 : ℝ) ^ (f (x₀+x)).val|^2 =
      ∑ v ∈ pts W, ∑ x ∈ pts W, (-1 : ℝ) ^ (dOne f v (x₀+x)).val := by
  rw [sq_abs, sq, mul_sum, sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [dOne, phase_add, ← sum_mul]
  have h : (∑ v ∈ pts W, (-1 : ℝ) ^ (f (x₀+x+v)).val) =
      ∑ v ∈ pts W, (-1 : ℝ) ^ (f (x₀+v)).val := by
    simpa only [add_right_comm x₀ x] using shift_phase W f x₀ (mem_pts.mp hx)
  rw [h]

/-- Outside the right radical, translating the difference by a suitable
direction negates its sign at every point of the affine source. -/
private lemma difference_zero (W : Submodule k V) (f : V → k) (x₀ : V)
    (B : LinearMap.BilinForm k V)
    (h : ∀ x ∈ W, ∀ u ∈ W, ∀ v ∈ W, dTwo f (x₀+x) u v = B u v)
    {v : V} (hv : v ∈ W) (hn : v ∉ rad B W) :
    ∑ x ∈ pts W, (-1 : ℝ) ^ (dOne f v (x₀+x)).val = 0 := by
  have hex : ∃ u ∈ W, B u v ≠ 0 := by
    by_contra! he
    exact hn (mem_rad.mpr ⟨hv, he⟩)
  obtain ⟨u, hu, huv⟩ := hex
  have hs := shift_phase W (dOne f v) x₀ hu
  apply (show ∀ a : ℝ, a = -a → a = 0 from by intro a ha; linarith)
  refine hs.symm.trans ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun x hx ↦ phase_flip _ _ ?_
  have hd : dOne f v (x₀+x+u) + dOne f v (x₀+x) = B u v := by
    rw [← h x (mem_pts.mp hx) u hu v hv]
    simp only [dOne, dTwo, add_assoc]
  rwa [hd]

private lemma rad_normalization (W : Submodule k V) (B : LinearMap.BilinForm k V) :
    ((pts (rad B W)).card : ℝ) * (pts W).card =
      ((2 : ℝ)^(-((brank B W : ℝ)/2)) * (pts W).card)^2 := by
  have hc : ((pts W).card : ℝ) = (2 : ℝ)^(brank B W) * (pts (rad B W)).card := by
    rw [card_pts, card_pts, ← rank_rad B W, pow_add]
    push_cast
    rfl
  have hp : ((2 : ℝ)^(-((brank B W : ℝ)/2)))^2 = ((2 : ℝ)^(brank B W))⁻¹ := by
    rw [← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      show -((brank B W : ℝ)/2) * ↑(2 : ℕ) = -(brank B W : ℝ) by push_cast; ring,
      rpow_neg (by norm_num : (0 : ℝ) ≤ 2), rpow_natCast]
  rw [mul_pow, hp, sq, ← mul_assoc, hc, inv_mul_cancel_left₀ (by positivity)]

/-- A rank-r quadratic phase has bias at most 2^(-r/2). Only differences
inside the tested affine subspace are needed. -/
theorem quadratic_sum (W : Submodule k V) (f : V → k) (x₀ : V)
    (B : LinearMap.BilinForm k V)
    (h : ∀ x ∈ W, ∀ u ∈ W, ∀ v ∈ W, dTwo f (x₀+x) u v = B u v) :
    |∑ x ∈ pts W, (-1 : ℝ) ^ (f (x₀+x)).val| ≤
      (2 : ℝ)^(-((brank B W : ℝ)/2)) * (pts W).card := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [square_phase_sum, ← rad_normalization]
  have hsub : pts (rad B W) ⊆ pts W :=
    fun _ hx ↦ mem_pts.mpr (mem_rad.mp (mem_pts.mp hx)).1
  rw [← sum_subset hsub (fun v hv hn ↦ difference_zero W f x₀ B h
    (mem_pts.mp hv) (fun hm ↦ hn (mem_pts.mpr hm)))]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ ↦ ?_
  have hle : ∀ x : V, (-1 : ℝ) ^ (dOne f v (x₀+x)).val ≤ 1 := by
    intro x
    rcases bits (dOne f v (x₀+x)) with h | h <;> simp [h, ZMod.val_one]
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := pts W) (fun x _ ↦ hle x)

end Quadratic

variable {E : Type} [Field E] [Fintype E] [Algebra k E] [CharP E 2]

/-- Averaging the quadratic bounds for first differences of the cubic. -/
theorem average_polar (W : Submodule k (Fin 3 → E)) (x₀ : Fin 3 → E) (ℓ : E →ₗ[k] k) :
    (|∑ x ∈ pts W, (-1 : ℝ) ^ (ℓ (cubic (x₀+x))).val| / (pts W).card)^2 *
      (pts W).card ≤ ∑ v ∈ pts W, (2 : ℝ)^(-((brank (polar ℓ v) W : ℝ)/2)) := by
  change (|∑ x ∈ pts W, (-1 : ℝ) ^ (phaseBit ℓ (x₀+x)).val| / (pts W).card)^2 *
      (pts W).card ≤ _
  rw [div_pow, sq ((pts W).card : ℝ), ← div_div, div_mul_cancel₀ _ (pts_pos W).ne',
    div_le_iff₀ (pts_pos W), square_phase_sum, sum_mul]
  refine sum_le_sum fun v _ ↦ (le_abs_self _).trans ?_
  exact quadratic_sum W (dOne (phaseBit ℓ) v) x₀ (polar ℓ v)
    (fun x _ u _ w _ ↦ dOne_polar ℓ (x₀+x) v u w)

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.square_phase_sum
#print axioms ExplicitRIP.Cubic.quadratic_sum
#print axioms ExplicitRIP.Cubic.average_polar

