import CubicAxisBase

/-! # Double counting in restricted binary radicals -/

open Module Finset ExplicitRIP.Walsh LinearMap

namespace ExplicitRIP.Cubic
noncomputable section

local notation "k" => ZMod 2


section

variable {V : Type} [AddCommGroup V] [Module k V] [Fintype V]

lemma pts_rpow (W : Submodule k V) :
    ((pts W).card : ℝ) = (2:ℝ) ^ (finrank k W : ℝ) := by
  rw [card_pts, Real.rpow_natCast, Nat.cast_pow]
  norm_num

lemma pts_rad (B : LinearMap.BilinForm k V) (W : Submodule k V) :
    ((pts (rad B W)).card : ℝ) =
    (2:ℝ) ^ (-(brank B W : ℝ)) * (pts W).card := by
  rw [pts_rpow, pts_rpow, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  congr 1
  have h : (brank B W : ℝ) + finrank k (rad B W) = finrank k W := by
    exact_mod_cast rank_rad B W
  linarith

/-- An isotropic subspace retains a fraction at least 2^(-rank/2)
of its points in the restricted radical. -/
lemma pts_iso {B : LinearMap.BilinForm k V} (hs : B.IsSymm)
    {U W : Submodule k V} (hu : U ≤ W) (hi : U ≤ B.orthogonal U) :
    (2 : ℝ) ^ (-((brank B W : ℝ)/2)) * (pts U).card ≤
      ((pts (U ⊓ rad B W)).card : ℝ) := by
  rw [pts_rpow, pts_rpow, ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  have h : 2 * (finrank k U : ℝ) ≤ brank B W + 2 * (finrank k ↥(U ⊓ rad B W) : ℝ) := by
    exact_mod_cast isotropic_bound hs hu hi
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end

variable {E : Type} [Field E] [Fintype E] [Algebra k E] [CharP E 2]

local notation "V" => Fin 3 → E

omit [Fintype E] [CharP E 2] in
private lemma axis_map_sub (W : Submodule k V) (v : V) :
    (axisSpace W v).map (axis v) ≤ W := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
  exact ha

omit [Fintype E] in
private lemma axis_isotropic (ℓ : E →ₗ[k] k) (W : Submodule k V) (v x : V) :
    let U := (axisSpace W v).map (axis v)
    U ≤ (polar ℓ x).orthogonal U := by
  intro U y hy z hz
  obtain ⟨a, _, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨b, _, rfl⟩ := Submodule.mem_map.mp hz
  rw [polar_apply, axis_apply, axis_apply, det3_smul, det3_flip, det3_smul,
    det3_self, mul_zero, mul_zero, map_zero]

omit [Fintype E] [CharP E 2] in
private lemma swap_rad (ℓ : E →ₗ[k] k) (W : Submodule k V) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) :
    y ∈ rad (polar ℓ x) W ↔ x ∈ rad (polar ℓ y) W := by
  have he (z : V) : polar ℓ x z y = polar ℓ y z x := by
    rw [polar_apply, polar_apply, det3_flip, det3_swap, det3_flip y x z]
  simp only [mem_rad, hx, hy, true_and, he]

open scoped Classical in
private lemma double_count (ℓ : E →ₗ[k] k) (W : Submodule k V)
    (v : V) (hv : v ≠ 0) (x : V) (hx : x ∈ W) :
    (2:ℝ)^(-((brank (polar ℓ x) W : ℝ)/2)) * (pts (axisSpace W v)).card ≤
      ∑ a ∈ pts (axisSpace W v),
        if x ∈ pts (rad (polar ℓ (a • v)) W) then (1:ℝ) else 0 := by
  classical
  let U := (axisSpace W v).map (axis v)
  have hc : (pts U).card = (pts (axisSpace W v)).card := by
    unfold U
    rw [card_pts, card_pts, map_dim_inj (f := axis v) (axis_inj (v := v) hv)]
  have h := pts_iso (polar_sym ℓ x) (axis_map_sub W v) (axis_isotropic ℓ W v x)
  rw [← hc]
  refine le_trans h (le_of_eq ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine (card_bij (fun a _ ↦ axis v a) ?_ (fun a _ b _ e ↦ axis_inj (v := v) hv e) ?_).symm
  · intro a ha
    obtain ⟨ha, hax⟩ := mem_filter.mp ha
    refine mem_pts.mpr ⟨Submodule.mem_map.mpr ⟨a, mem_pts.mp ha, rfl⟩, ?_⟩
    exact (swap_rad ℓ W hx (mem_axis.mp (mem_pts.mp ha))).mpr (mem_pts.mp hax)
  · intro y hy
    obtain ⟨hu, hh⟩ := mem_pts.mp hy
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hu
    exact ⟨a, mem_filter.mpr ⟨mem_pts.mpr ha,
      mem_pts.mpr ((swap_rad ℓ W hx (mem_axis.mp ha)).mp hh)⟩, rfl⟩

/-- A lower bound on the full-space average of the square root of the
radical fraction is also a lower bound on the average radical fraction
along every nonzero axis. -/
theorem axis_average (ℓ : E →ₗ[k] k) (W : Submodule k V)
    (v : V) (hv : v ≠ 0) {u : ℝ}
    (h : u * (pts W).card ≤ ∑ x ∈ pts W, (2:ℝ)^(-((brank (polar ℓ x) W : ℝ)/2))) :
    u * (pts (axisSpace W v)).card ≤
      ∑ a ∈ pts (axisSpace W v), (2:ℝ)^(-(brank (polar ℓ (a • v)) W : ℝ)) := by
  classical
  let A := axisSpace W v
  apply le_of_mul_le_mul_right _ (pts_pos W)
  rw [mul_right_comm, sum_mul]
  refine (mul_le_mul_of_nonneg_right h (pts_pos A).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum fun x hx ↦ double_count ℓ W v hv x (mem_pts.mp hx)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← pts_rad, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have he (z : V) : (pts W).filter (fun x ↦ x ∈ pts (rad (polar ℓ z) W)) =
      pts (rad (polar ℓ z) W) := by
    rw [filter_mem_eq_inter]
    exact inter_eq_right.mpr fun _ hy ↦ mem_pts.mpr (mem_pts.mp hy).1
  rw [he]

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.pts_iso
#print axioms ExplicitRIP.Cubic.axis_average
