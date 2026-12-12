import SignListCoordinate
import AssemblyBatches

/-! # Orthogonal one-factor decompositions and energy identities -/

open Finset ExplicitRIP.Assembly

namespace ExplicitRIP.SignList
noncomputable section

variable {B X : Type} [DecidableEq B] [Fintype X] [DecidableEq X] {U : X → X → ℝ}

omit [Fintype X] [DecidableEq X] in
lemma slices_ext (b : B) {w v : Space B X}
    (h : ∀ r x, slice b w r x = slice b v r x) : w = v := by
  apply PiLp.ext
  intro p
  simpa only [slice,glue_recover] using h (fun j ↦ p j.1) (p b)

lemma FlatOrthogonal.project_coeff (hU : FlatOrthogonal U) (b : B) (s t : X)
    (w : Space B X) (r : Other b X) :
    coeff U (slice b (siteProj U b s w) r) t =
      if s = t then coeff U (slice b w r) s else 0 := by
  simp only [coeff, slice_project, mul_assoc, ← mul_sum, hU.orthC, mul_ite, mul_one, mul_zero]

theorem FlatOrthogonal.site_mul (hU : FlatOrthogonal U) (b : B) (s t : X) (w : Space B X) :
    siteProj U b t (siteProj U b s w) = if s = t then siteProj U b s w else 0 := by
  apply slices_ext b
  intro r x
  rw [slice_project, hU.project_coeff]
  by_cases h : s = t
  · rw [← h, ite_eq_left rfl, ite_eq_left rfl, slice_project]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    rfl

/-- The projections sum to the identity on every vector. -/
theorem FlatOrthogonal.site_resolution (hU : FlatOrthogonal U) (b : B) (w : Space B X) :
    ∑ s, siteProj U b s w = w := by
  apply slices_ext b
  intro r x
  change (∑ s, siteProj U b s w) (glue b x r) = slice b w r x
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ s, slice b (siteProj U b s w) r x) = _
  simp only [slice_project, hU.expand]

variable [Fintype B]

theorem FlatOrthogonal.project_norm (hU : FlatOrthogonal U) (b : B) (s : X) (w : Space B X) :
    ‖siteProj U b s w‖^2 = ∑ r : Other b X, ‖coeff U (slice b w r) s‖^2 := by
  rw [norm_slices b]
  simp only [slice_project, norm_mul, mul_pow, ← mul_sum, hU.column_unit, mul_one]

theorem FlatOrthogonal.site_energy (hU : FlatOrthogonal U) (b : B) (w : Space B X) :
    (∑ s, ‖siteProj U b s w‖^2) = ‖w‖^2 := by
  simp only [hU.project_norm]
  rw [sum_comm, norm_slices b]
  exact sum_congr rfl fun _ _ ↦ hU.parseval _

omit [Fintype B] [DecidableEq X] in
lemma coeff_slice_sub (U : X → X → ℝ) (b : B) (w v : Space B X) (r : Other b X) (t : X) :
    coeff U (slice b (w-v) r) t = coeff U (slice b w r) t - coeff U (slice b v r) t := by
  simp only [coeff, slice, PiLp.sub_apply, sub_mul, sum_sub_distrib]

/-- The projector law consumed by the batch assembly theorem. -/
theorem FlatOrthogonal.projector (hU : FlatOrthogonal U) (b : B) (s : X) :
    Projector (fun w ↦ ‖w‖^2) (siteProj U b s) := by
  constructor
  · intro w
    rw [hU.site_mul, ite_eq_left rfl]
  · intro w
    simp only [norm_slices b]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← hU.parseval (slice b w r), ← hU.parseval (slice b (siteProj U b s w) r),
      ← hU.parseval (slice b (w - siteProj U b s w) r), ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [coeff_slice_sub, hU.project_coeff]
    by_cases h : s = t
    · simp [h]
    · simp [h]

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.site_resolution
#print axioms ExplicitRIP.SignList.FlatOrthogonal.site_energy
#print axioms ExplicitRIP.SignList.FlatOrthogonal.projector

