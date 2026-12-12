import CrossGeometryLabels

/-! # The binary pairing on the two free coordinates of a matched block -/

open Finset
open scoped Matrix

namespace ExplicitRIP.Geometry
noncomputable section

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {m : ℕ} {a g t : K}

abbrev Free (K : Type) (m : ℕ) := V K m × V K m

/-- The symmetric mixed trace pairing for a fixed nonzero direction. -/
def mixed (m : ℕ) (t : K) : LinearMap.BilinForm (ZMod 2) (Free K m) :=
  LinearMap.mk₂ (ZMod 2)
    (fun x y ↦ Algebra.trace (ZMod 2) K (t⁻¹ * ((x.1 ⬝ᵥ y.2) + (x.2 ⬝ᵥ y.1))))
    (fun x y z ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, mul_add, map_add]
      ac_rfl)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, ← smul_add,
        mul_smul_comm, map_smul])
    (fun x y z ↦ by
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, mul_add, map_add]
      ac_rfl)
    (fun c x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, ← smul_add,
        mul_smul_comm, map_smul])

lemma mixed_apply (t : K) (x y : Free K m) :
    mixed m t x y = Algebra.trace (ZMod 2) K (t⁻¹ * ((x.1 ⬝ᵥ y.2) + (x.2 ⬝ᵥ y.1))) := rfl

lemma mixed_symm (t : K) (x y : Free K m) : mixed m t x y = mixed m t y x := by
  rw [mixed_apply, mixed_apply, dotProduct_comm x.1, dotProduct_comm x.2, add_comm]

/-- The two remaining phases are unimodular functions on separate sides. -/
def sidePhase (t : K) (x : Free K m) := χ (t⁻¹ * (x.2 ⬝ᵥ x.1))

@[simp] lemma norm_sidePhase (t : K) (x : Free K m) : ‖sidePhase t x‖ = 1 :=
  norm_χ _

theorem phase_factor (t : K) (X y z w : V K m) :
    χ (t⁻¹ * ((z+w) ⬝ᵥ (X+y))) =
      sidePhase t (X,z) * sidePhase t (y,w) * Walsh.χ (mixed m t) (X,z) (y,w) := by
  change _ = χ (t⁻¹ * (z ⬝ᵥ X)) * χ (t⁻¹ * (w ⬝ᵥ y)) *
    χ (t⁻¹ * ((X ⬝ᵥ w) + (z ⬝ᵥ y)))
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm X w]
  simp only [mul_add, χ_add]
  ring

variable [Fintype K]

theorem mixed_separating (m : ℕ) (ht : t ≠ 0) : (mixed m t).SeparatingLeft := by
  intro x hx
  have h (v : V K m) (hv : ∀ y, Algebra.trace (ZMod 2) K (t⁻¹ * (v ⬝ᵥ y)) = 0) :
      v = 0 := by
    have h' : t⁻¹ • v = 0 := by
      apply (TracePencil.traceDot_nondegenerate (K := ZMod 2) (F := K) (m := m)).1
      intro y
      change Algebra.trace (ZMod 2) K ((t⁻¹ • v) ⬝ᵥ y) = 0
      rw [smul_dotProduct, smul_eq_mul, hv]
    exact (smul_eq_zero.mp h').resolve_left (inv_ne_zero ht)
  apply Prod.ext
  · exact h x.1 (fun y ↦ by simpa only [mixed_apply, dotProduct_zero, add_zero] using hx (0,y))
  · exact h x.2 (fun y ↦ by simpa only [mixed_apply, dotProduct_zero, zero_add] using hx (y,0))

theorem mixed_nondegenerate (m : ℕ) (ht : t ≠ 0) : (mixed m t).Nondegenerate :=
  ⟨mixed_separating m ht, fun x hx ↦ mixed_separating m ht x
    (fun y ↦ (mixed_symm t x y).trans (hx y))⟩

/-- Point labels inside a block with a fixed sum B of the two color matrices. -/
def leftPoint (t : K) (B : Mtx K m) (l : V K m) (u : Free K m) : Point K m :=
  linePoint t u.1 (leftLabel t B u.1 l) u.2

def rightPoint (t : K) (B : Mtx K m) (l : V K m) (u : Free K m) : Point K m :=
  linePoint t u.1 (rightLabel t B u.1 l) u.2

/-- Distinct labels do not interact. Inside one block the entries are the binary
Walsh kernel, normalized by q, up to one unimodular phase on each side. -/
theorem cross_labels [CharP K 2] [DecidableEq K] (hag : a+g=t) (ht : t ≠ 0)
    {B D : V K m → Mtx K m} (hB : ∀ X, (B X).IsSymm) (hD : ∀ y, (D y).IsSymm)
    (M : Mtx K m) (l r : V K m) (x y : Free K m) (hM : B x.1 + D y.1 = M) :
    cross a g B D (leftPoint t M l x) (rightPoint t M r y) =
      if l=r then sidePhase t x * sidePhase t y * Walsh.χ (mixed m t) x y /
        Fintype.card (V K m) else 0 := by
  simp only [leftPoint, rightPoint, cross_eq hag ht hB hD, hM, label_match,
    leftLabel_twice, rightLabel_twice, phase_factor]

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.mixed_nondegenerate
#print axioms ExplicitRIP.Geometry.cross_labels
