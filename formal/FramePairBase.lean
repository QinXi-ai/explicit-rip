import AssemblyProjection
import WeightedMask

/-! # Two group inputs lifted into the first seed space -/

open Finset Real
open scoped ComplexConjugate

namespace ExplicitRIP.Frame
noncomputable section

variable {S L Z R N E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [Fintype S] [Fintype L] [Fintype Z] [Fintype R] [Fintype N]

/-- Only the orthogonal projector law and conservation of energy are needed. -/
structure Resolution (P : S → E →ₗ[ℂ] E) : Prop where
  projector : ∀ s, Assembly.Projector (fun w ↦ ‖w‖^2) (P s)
  energy : ∀ w, (∑ s, ‖P s w‖^2) = ‖w‖^2

/-- One second-seed block tensored with the identity on the first seed space. -/
def blockVector (C : N → L × R → ℝ) (τ : L) (u : R → E) (n : N) : E :=
  ∑ k, (C n (τ,k) : ℂ) • u k

def pairBlock (C D : N → L × R → ℝ) (τ σ : L) (u v : R → E) : ℂ :=
  ∑ n, inner ℂ (blockVector C τ u n) (blockVector D σ v n)

/-- The right input can depend on the left first seed s. Its independence
from the left second seed τ is what permits the merge estimate. -/
def pairForm (b : ℂ) (C D : N → L × R → ℝ) (M : Z → S → S → Finset (L × L))
    (u : S → L → Z → R → E) (v : S → S → L → Z → R → E) : ℂ :=
  b * ∑ z, ∑ s, ∑ r, ∑ e ∈ M z s r, pairBlock C D e.1 e.2 (u s e.1 z) (v s r e.2 z)

/-- Being fixed by the projector of one's own first seed. -/
def InSeed (P : S → E →ₗ[ℂ] E) (u : S → L → Z → R → E) : Prop :=
  ∀ s τ z k, P s (u s τ z k) = u s τ z k

def groupEnergy (u : S → L → Z → R → E) : ℝ :=
  ∑ s, ∑ τ, ∑ z, ∑ k, ‖u s τ z k‖^2

def degreeEnergy (d : Z → S → L → ℝ) (u : S → L → Z → R → E) : ℝ :=
  ∑ s, ∑ τ, ∑ z, d z s τ * ∑ k, ‖u s τ z k‖^2

def mergedEnergy (P : S → E →ₗ[ℂ] E) (v : S → S → L → Z → R → E) : ℝ :=
  ∑ s, ∑ r, ∑ σ, ∑ z, ∑ k, ‖P s (v s r σ z k)‖^2

lemma mergedEnergy_const {P : S → E →ₗ[ℂ] E} (hP : Resolution P)
    (v : S → L → Z → R → E) : mergedEnergy P (fun _ ↦ v) = groupEnergy v := by
  rw [mergedEnergy, sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ hP.energy _

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.mergedEnergy_const
