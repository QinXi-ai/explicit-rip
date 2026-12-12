import SignListOrthogonal

/-! # One-factor projections on complex Euclidean space -/

open Finset Function

namespace ExplicitRIP.SignList
noncomputable section

/-- Coordinates of all tensor factors except the distinguished one. -/
abbrev Other {B : Type} (b : B) (X : Type) := {j : B // j ≠ b} → X

abbrev Space (B X : Type) := EuclideanSpace ℂ (B → X)

variable {B X : Type} [DecidableEq B]

def glue (b : B) (x : X) (r : Other b X) : B → X :=
  (Equiv.piSplitAt b (fun _ ↦ X)).symm (x,r)

@[simp] lemma glue_self (b : B) (x : X) (r : Other b X) : glue b x r b = x := by
  simp [glue, Equiv.piSplitAt_symm_apply]

lemma glue_ne {b j : B} (hne : j ≠ b) (x : X) (r : Other b X) :
    glue b x r j = r ⟨j,hne⟩ := by
  simp [glue, Equiv.piSplitAt_symm_apply,hne]

@[simp] lemma update_glue (b : B) (x y : X) (r : Other b X) :
    update (glue b x r) b y = glue b y r := by
  funext j
  by_cases h : j = b
  · simp [h]
  rw [update_of_ne h, glue_ne h, glue_ne h]

lemma glue_injective (b : B) (x : X) : Injective (glue b x) := by
  intro r s h
  exact congrArg Prod.snd ((Equiv.piSplitAt b (fun _ ↦ X)).symm.injective h)

lemma glue_recover (b : B) (p : B → X) : glue b (p b) (fun j ↦ p j.1) = p :=
  (Equiv.piSplitAt b (fun _ ↦ X)).symm_apply_apply p

variable [Fintype X] [Fintype B]

lemma card_other (b : B) :
    Fintype.card (Other b X) = Fintype.card X ^ (Fintype.card B - 1) := by
  rw [Fintype.card_fun, Fintype.card_subtype_compl (fun j ↦ j = b), Fintype.card_subtype_eq]

lemma sum_lines {M : Type} [AddCommMonoid M] (b : B) (g : (B → X) → M) :
    (∑ p, g p) = ∑ r : Other b X, ∑ x, g (glue b x r) := by
  rw [← (Equiv.piSplitAt b (fun _ ↦ X)).symm.sum_comp g, Fintype.sum_prod_type_right]
  rfl

def slice (b : B) (w : Space B X) (r : Other b X) (x : X) := w (glue b x r)

lemma norm_slices (b : B) (w : Space B X) :
    ‖w‖^2 = ∑ r : Other b X, ∑ x, ‖slice b w r x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_lines b]
  rfl

/-- A column projection in the factor b, acting as the identity elsewhere. -/
def siteProj (U : X → X → ℝ) (b : B) (s : X) : Space B X →ₗ[ℂ] Space B X where
  toFun w := WithLp.toLp 2 fun p ↦
    (∑ x, w (update p b x) * (U x s : ℂ)) * (U (p b) s : ℂ)
  map_add' v w := by
    apply PiLp.ext
    intro p
    simp only [PiLp.add_apply, add_mul, sum_add_distrib]
  map_smul' c w := by
    apply PiLp.ext
    intro p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]

omit [Fintype B] in
lemma siteProj_apply (U : X → X → ℝ) (b : B) (s : X) (w : Space B X) (p : B → X) :
    siteProj U b s w p =
      (∑ x, w (update p b x) * (U x s : ℂ)) * (U (p b) s : ℂ) := rfl

omit [Fintype B] in
lemma slice_project (U : X → X → ℝ) (b : B) (s : X) (w : Space B X)
    (r : Other b X) (x : X) :
    slice b (siteProj U b s w) r x = coeff U (slice b w r) s * (U x s : ℂ) := by
  simp only [slice, siteProj_apply, update_glue, glue_self, coeff]

omit [Fintype B] in
/-- Different batch projections commute because their coordinate
updates are disjoint, without any relation between the two bases. -/
theorem siteProj_commute (U V : X → X → ℝ) {b c : B} (hne : b ≠ c) (s t : X) :
    Function.Commute (siteProj U b s) (siteProj V c t) := by
  intro w
  apply PiLp.ext
  intro p
  simp only [siteProj_apply, update_of_ne hne, update_of_ne hne.symm, update_comm hne, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
  ring

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.siteProj_commute
#print axioms ExplicitRIP.SignList.norm_slices

