import SignListFrameBatch

/-!
# The auxiliary frame on an arbitrary set of group labels

The scalar labels have a fixed bijection with batches and positions.
The first-seed projectors are stated directly on scalar labels, so a
subset from a geometric argument can be used without changing indices.
-/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest ExplicitRIP.Assembly

namespace ExplicitRIP.SignList
noncomputable section

section Relabel

variable {K B I X E : Type} [Fintype X] [AddCommGroup E] [Module ℂ E]

theorem compress_reindex (e : K ≃ B × I)
    {P : B × I → X → E →ₗ[ℂ] E} {en : E → ℝ} {d : ℝ}
    (h : ∀ D, Compress D Prod.fst P en d) (D : Finset K) :
    Compress D (fun a ↦ (e a).1) (fun a ↦ P (e a)) en d := by
  classical
  intro c J hJ w
  let f (z : K × X) := (e z.1,z.2)
  have hi : Function.Injective f := fun _ _ h ↦
    Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun t : (B × I) × X ↦ t.2) h)
  have hs : J.image f ⊆ inBatch (D.image e) Prod.fst c X := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := (mem_batch D _ c z).mp (hJ hz)
    exact (mem_batch _ _ c _).mpr ⟨mem_image_of_mem e ha,hb⟩
  have ht := h _ c _ hs w
  rw [sum_image hi.injOn,card_image_of_injective _ hi] at ht
  exact ht

end Relabel

/-- The three actual real matrix factors and the associated first-seed
orthogonal projections. The parameter T is the insertion row space. -/
structure FrameData (K B I H X T U N L R : Type)
    [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
    [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (ℓ : ℝ) where
  e : K ≃ B × I
  b : B × I → H → ℝ
  S : B × I → X → T → U → ℝ
  C : B × I → N → L × R → ℝ
  P : K → X → EuclideanSpace ℂ T →ₗ[ℂ] EuclideanSpace ℂ T
  hb : ScalarFrame b
  hS : SeedData S
  hC : FamilyTests ℓ C
  hℓ : 1 + log (Fintype.card L : ℝ) ≤ ℓ
  project : ∀ a s, P a s =
    (synth (S (e a) s)).comp (LinearMap.adjoint (synth (S (e a) s)))
  resolution : ∀ a, Resolution (P a)
  commute : ∀ a g, (e a).1 ≠ (e g).1 → ∀ s t, Function.Commute (P a s) (P g t)
  compress : ∀ D, Compress D (fun a ↦ (e a).1) P (fun w ↦ ‖w‖^2) (listBound (Fintype.card X))

namespace FrameData

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (D : FrameData K B I H X T U N L R ℓ)

def batch (a : K) : B := (D.e a).1

def A (a : K) (s : X) (τ : L) :=
  frameEntry D.b D.S D.C (D.e a) s τ

def G (a : K) (s : X) (τ : L) (g : K) (t : X) (υ : L) :=
  frameGram D.b D.S D.C (D.e a) s τ (D.e g) t υ

def lift (a : K) (s : X) := liftVector (R := R) (D.S (D.e a) s)

theorem flat (a : K) (s : X) (τ : L) (p : H × T × N) (j : U × R) :
    D.A a s τ p j = (↑(√(Fintype.card (H × T × N) : ℝ)) : ℂ)⁻¹ ∨
    D.A a s τ p j = -(↑(√(Fintype.card (H × T × N) : ℝ)) : ℂ)⁻¹ := by
  simpa only [A, Complex.ofReal_inv] using frame_entry_sign D.hb D.hS D.hC (D.e a) s τ p j

theorem lift_fixed (a : K) (s : X) (v : U × R → ℂ) (k : R) :
    D.P a s (D.lift a s v k) = D.lift a s v k := by
  classical
  rw [D.project, LinearMap.comp_apply, lift, liftVector, synth_left_inverse]
  exact fun r t ↦ by simpa using D.hS.gram (D.e a) s s r t

theorem lift_energy (a : K) (s : X) (v : U × R → ℂ) :
    (∑ k, ‖D.lift a s v k‖^2) = ∑ j, ‖v j‖^2 := D.hS.lift_energy _ _ _

theorem gram_bound (a : K) (s : X) (τ : L) (g : K) (t : X) (υ : L) (v : U × R → ℂ) :
    (∑ j, ‖∑ k, D.G a s τ g t υ j k * v k‖^2) ≤ 16 * ∑ k, ‖v k‖^2 :=
  frame_gram_bound D.hb D.hS _ _ _ _ _ _ (D.hC.bounded _) (D.hC.bounded _) _

theorem cross {a g : K} (h : D.batch a ≠ D.batch g) :
    CrossTests (net R) ℓ (D.C (D.e a)) (D.C (D.e g)) :=
  D.hC.cross _ _ (fun he ↦ h (congrArg Prod.fst he))

theorem scalar_cross {a g : K} (h : D.batch a ≠ D.batch g) :
    ‖inner ℂ (scalarColumn D.b (D.e a)) (scalarColumn D.b (D.e g))‖ ≤
      2 / √(Fintype.card H:ℝ) :=
  D.hb.complex_cross h

end FrameData

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.compress_reindex
#print axioms ExplicitRIP.SignList.FrameData.flat
#print axioms ExplicitRIP.SignList.FrameData.lift_fixed
#print axioms ExplicitRIP.SignList.FrameData.gram_bound
#print axioms ExplicitRIP.SignList.FrameData.cross

