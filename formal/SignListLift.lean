import SignListTensor
import SignListSynthesis
import SignListCompress

/-!
# First-seed insertion matrices

A fixed identification e indexes the remaining tensor factors by a
single type U. Restricting the full flat tensor basis to a prescribed
seed gives the real entries of the insertion matrix and its complex lift.
-/

open Finset

namespace ExplicitRIP.SignList
noncomputable section

variable {B I X U : Type} [DecidableEq B] [Fintype B]

def seedEntry (e : ∀ b : B, U ≃ Other b X) (W : X → X → ℝ) (σ : I × X → Bool)
    (a : B × I) (s : X) (p : B → X) (r : U) :=
  tensor (factors W σ a) p (glue a.1 s (e a.1 r))

variable [Fintype X] [Fintype U]

/-- One common input type for all batches. -/
def indexing (h : Fintype.card U = Fintype.card X ^ (Fintype.card B - 1))
    (b : B) : U ≃ Other b X :=
  Fintype.equivOfCardEq (h.trans (card_other b).symm)

lemma sum_seed_basis {M : Type} [AddCommMonoid M] (e : ∀ b : B, U ≃ Other b X)
    (b : B) (g : (B → X) → M) :
    (∑ q, g q) = ∑ s, ∑ r, g (glue b s (e b r)) := by
  rw [sum_lines b g, sum_comm]
  exact sum_congr rfl fun s _ ↦ ((e b).sum_comp (fun r ↦ g (glue b s r))).symm

variable [DecidableEq X] [DecidableEq U] {W : X → X → ℝ}

/-- Complex extension of the real insertion matrix. -/
def seedLift (e : ∀ b : B, U ≃ Other b X) (W : X → X → ℝ) (σ : I × X → Bool)
    (a : B × I) (s : X) : EuclideanSpace ℂ U →ₗ[ℂ] Space B X :=
  synth (seedEntry e W σ a s)

omit [DecidableEq U] [Fintype U] in
theorem FlatOrthogonal.seed_flat (hW : FlatOrthogonal W) (e : ∀ b : B, U ≃ Other b X)
    (σ : I × X → Bool) (a : B × I) (s : X) (p : B → X) (r : U) :
    (Fintype.card (B → X) : ℝ) * (seedEntry e W σ a s p r)^2 = 1 :=
  (hW.tensor_basis σ a).flat p _

omit [Fintype U] in
theorem FlatOrthogonal.seed_gram (hW : FlatOrthogonal W) (e : ∀ b : B, U ≃ Other b X)
    (σ : I × X → Bool) (a : B × I) (s t : X) (r v : U) :
    (∑ p, seedEntry e W σ a s p r * seedEntry e W σ a t p v) =
      if s = t ∧ r = v then 1 else 0 := by
  unfold seedEntry
  rw [(hW.tensor_basis σ a).orth]
  simp [glue]

theorem FlatOrthogonal.seed_lift_norm (hW : FlatOrthogonal W) (e : ∀ b : B, U ≃ Other b X)
    (σ : I × X → Bool) (a : B × I) (s : X) (v : EuclideanSpace ℂ U) :
    ‖seedLift e W σ a s v‖ = ‖v‖ := by
  exact synth_norm (M := seedEntry e W σ a s)
    (fun r t ↦ by simpa using hW.seed_gram e σ a s s r t) v

theorem FlatOrthogonal.seed_lift_resolution (hW : FlatOrthogonal W)
    (e : ∀ b : B, U ≃ Other b X) (σ : I × X → Bool) (a : B × I) (w : Space B X) :
    ∑ s, seedLift e W σ a s (LinearMap.adjoint (seedLift e W σ a s) w) = w := by
  apply PiLp.ext
  intro p
  let M := tensor (factors W σ a)
  let g (q : B → X) := coeff M (fun x ↦ w x) q * (M p q : ℂ)
  have he : ∑ q, g q = w p := (hW.tensor_basis σ a).expand (fun x ↦ w x) p
  rw [sum_seed_basis e a.1 g] at he
  simp only [WithLp.ofLp_sum, Finset.sum_apply, seedLift, synth_apply, adjoint_apply]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ mul_comm _ _

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_flat
#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_gram
#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_lift_norm
#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_lift_resolution

