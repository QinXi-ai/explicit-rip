import AssemblyMixed

/-! # Total mixed energy for a modulated source plane -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A B Ω R Y : Type} [Fintype B] [Fintype Ω] [Fintype R] [Nonempty R] [DecidableEq Y]

/-- The first tests in the geometry section. They act on the modulated
signal before the opposite group's Fourier change and relabeling. -/
def tests (U : A → Submodule K (V K m)) (i : ∀ a, Freq (U a) ≃ Ω)
    (Z : R → Ω → Y) (D : A → V K m → R → Finset Y)
    (t : A → K) (y : V K m) (a : A) (s : R) :
    (Plane K m → E) →ₗ[ℂ] (Plane K m → E) :=
  testProj (U a) (t a) y (fun p ↦ selected (i a) (Z s) (D a p s))

set_option maxHeartbeats 900000 in
/-- One source plane, with an arbitrary fixed signal and point deletions.
No common eigenbasis over the different planes or classes is assumed. -/
theorem mixed_plane {C μ H u M : ℝ} {Z : R → Ω → Y} (h : FirstHits Z u M μ)
    (hC : 0 ≤ C) (hμ : 0 ≤ μ)
    {T : Finset A} {batch : A → B} {P : A → R → E →ₗ[ℂ] E}
    (hc : Compress T batch P (fun v ↦ ‖v‖^2) C)
    (hpart : ∀ a ∈ T, ∀ v, ∑ s, ‖P a s v‖^2 ≤ ‖v‖^2)
    {t : A → K} (ht : ∀ a ∈ T, t a ≠ 0) (y : V K m)
    (U : A → Submodule K (V K m)) (i : ∀ a, Freq (U a) ≃ Ω)
    (Vb : B → Submodule K (V K m)) (hU : ∀ a ∈ T, U a ≤ Vb (batch a))
    (D : A → V K m → R → Finset Y)
    (hcos : ∀ a ∈ T, OnCosets (Vb (batch a)) (D a))
    (hD : ∀ a ∈ T, ∀ p s, ((D a p s).card:ℝ) ≤ M)
    (w : Plane K m → E) (z : A → Plane K m → E)
    (hz : ∀ a ∈ T, en (z a) ≤ en w)
    (hex : ∑ a ∈ T, en (w-z a) ≤ H * en w)
    (S : ∀ a, V K m → V K m → Finset (U a))
    (hf : ∀ a ∈ T, ∀ p l (v : U a), v ∉ S a p l → lineSlice (t a) p (z a) (l+v) = 0)
    (hS : ∀ a ∈ T, ∀ p l, ((S a p l).card:ℝ) ≤ u * Fintype.card (U a)) :
    ∑ a ∈ T, ∑ s, en (pointwise (P a s) (tests U i Z D t y a s (z a))) ≤
      mixedCost C μ H (Fintype.card B) T.card * en w := by
  have hfix (a) (ha : a ∈ T) (s : R) :
      OnCosets (Vb (batch a)) (fun p ↦ selected (i a) (Z s) (D a p s)) := by
    intro p l hl
    simp only [hcos a ha p l hl]
  refine all_targets (F:=tests U i Z D t y) hC hμ hc hpart ?_ ?_ ?_ w z hz hex ?_
  · exact fun a ha s ↦ testProj_projector (ht a ha) _ _ _
  · intro a ha a' ha' hb s s' f
    have hu := hU a' ha'
    have hd := hfix a' ha' s'
    rw [← hb] at hu hd
    exact testProj_commute (hU a ha) hu (hfix a ha s) hd _ _ _ f
  · exact fun a _ a' _ s s' f ↦ testProj_lift _ _ _ _ _ f
  · exact fun a ha ↦ first_en h (ht a ha) (i a) y (z a) (D a) (hD a ha) (S a)
      (hf a ha) (hS a ha)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.mixed_plane
