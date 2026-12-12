import CrossGeometryCommon

/-! # Exact cross forms in common coordinates, including arbitrary line masks -/

open Finset
open scoped Matrix

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Fintype K] {m : ℕ} {a g t : K}

lemma sum_line_pairs {A : Type*} [AddCommMonoid A] (t : K)
    (f : Point K m → Point K m → A) :
    (∑ x, ∑ x', f x x') =
      ∑ X, ∑ y, ∑ p, ∑ r, ∑ z, ∑ w, f (linePoint t X p z) (linePoint t y r w) := by
  rw [sum_lines t (fun x ↦ ∑ x', f x x')]
  refine sum_congr rfl fun X _ ↦ ?_
  calc
    _ = ∑ p, ∑ y, ∑ r, ∑ z, ∑ w, f (linePoint t X p z) (linePoint t y r w) := by
      refine sum_congr rfl fun p _ ↦ ?_
      simp_rw [sum_lines t (f (linePoint t X p _))]
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ sum_comm
    _ = _ := sum_comm

/-- A complex mask may depend on both line labels, independently of the two
parameters along these lines. -/
def lineMask (t : K) (M : V K m → V K m → V K m → V K m → ℂ)
    (x x' : Point K m) : ℂ :=
  M x.2.1 (x.1 - t • x.2.2) x'.2.1 (x'.1 - t • x'.2.2)

variable [Algebra (ZMod 2) K] [CharP K 2] [DecidableEq K]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {B D : V K m → Mtx K m}

private lemma pair_of_lines (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm) (X y p r : V K m) (u v : V K m → E) (c : ℂ) :
    (∑ z, ∑ w, c * cross a g B D (linePoint t X p z) (linePoint t y r w) *
      inner ℂ (u z) (v w)) =
      if shift t (B X) (X+y) p = shift t (D y) (X+y) r then
        c * inner ℂ (lineFourier t X u y) (lineFourier t y v X)
      else 0 := by
  simp only [cross_common hag ht hB hD]
  split
  · simp only [mul_assoc, ← mul_sum, line_pair]
  · simp

/-- The full masked bilinear identity for arbitrary Hilbert-space coefficients.
The shift on either side depends only on that side's color map. -/
theorem cross_mask (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm) (M : V K m → V K m → V K m → V K m → ℂ)
    (u v : Point K m → E) :
    (∑ x, ∑ x', lineMask t M x x' * cross a g B D x x' * inner ℂ (u x) (v x')) =
      ∑ X, ∑ y, ∑ p₀,
        M X (shift t (B X) (X+y) p₀) y (shift t (D y) (X+y) p₀) *
          inner ℂ (common t B u X y p₀) (common t D v y X p₀) := by
  rw [sum_line_pairs t]
  refine sum_congr rfl fun X _ ↦ sum_congr rfl fun y _ ↦ ?_
  let F (p r : V K m) := M X p y r *
    inner ℂ (lineFourier t X (fun z ↦ u (linePoint t X p z)) y)
      (lineFourier t y (fun w ↦ v (linePoint t y r w)) X)
  calc
    _ = ∑ p, ∑ r, if shift t (B X) (X+y) p = shift t (D y) (X+y) r then F p r else 0 := by
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun r _ ↦ ?_
      have hm (z w : V K m) : lineMask t M (linePoint t X p z) (linePoint t y r w) =
          M X p y r := by simp [lineMask, linePoint]
      simp only [hm]
      exact pair_of_lines hag ht hB hD X y p r (fun z ↦ u (linePoint t X p z))
        (fun w ↦ v (linePoint t y r w)) (M X p y r)
    _ = _ := by
      rw [sum_matching]
      simp only [F, common, add_comm y X]

/-- A fixed operator between the two coefficient spaces commutes with the
coordinate transform, e.g. the first-factor cross operator tensored with I. -/
theorem cross_mask_map (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm) (M : V K m → V K m → V K m → V K m → ℂ)
    (A : F →ₗ[ℂ] E) (u : Point K m → E) (v : Point K m → F) :
    (∑ x, ∑ x', lineMask t M x x' * cross a g B D x x' * inner ℂ (u x) (A (v x'))) =
      ∑ X, ∑ y, ∑ p₀,
        M X (shift t (B X) (X+y) p₀) y (shift t (D y) (X+y) p₀) *
          inner ℂ (common t B u X y p₀) (A (common t D v y X p₀)) := by
  simpa only [common_map] using cross_mask hag ht hB hD M u (fun x ↦ A (v x))

theorem cross_form (hag : a+g=t) (ht : t ≠ 0) (hB : ∀ X, (B X).IsSymm)
    (hD : ∀ y, (D y).IsSymm) (u v : Point K m → E) :
    (∑ x, ∑ x', cross a g B D x x' * inner ℂ (u x) (v x')) =
      ∑ X, ∑ y, ∑ p₀, inner ℂ (common t B u X y p₀) (common t D v y X p₀) := by
  simpa only [lineMask, one_mul] using cross_mask hag ht hB hD (fun _ _ _ _ ↦ 1) u v

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.cross_mask_map
#print axioms ExplicitRIP.Geometry.cross_form
