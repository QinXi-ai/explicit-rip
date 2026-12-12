import FramePairPieces

/-! # Exact energies and degree majorants after first-seed projection -/

open Finset

namespace ExplicitRIP.Frame
noncomputable section

variable {S L Z T R : Type} [Fintype T] [Fintype S] [Fintype L] [Fintype Z] [Fintype R]
local notation "W" => EuclideanSpace ℂ T

/-- Accumulate over all coordinates of the ambient first-seed space. -/
private lemma collapse (w : Z → S → S → L → ℝ) (x : Z → S → S → L → R → W) :
    (∑ p : Piece Z S T, ∑ τ,
      w p.1 p.2.1 p.2.2.1 τ * ∑ k, ‖x p.1 p.2.1 p.2.2.1 τ k p.2.2.2‖^2) =
    ∑ z, ∑ s, ∑ r, ∑ τ, w z s r τ * ∑ k, ‖x z s r τ k‖^2 := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [← mul_sum, sum_comm]
  simp only [EuclideanSpace.norm_sq_eq]

private lemma collapse_seed {Q : S → W →ₗ[ℂ] W} (hQ : Resolution Q)
    (d : Z → S → L → ℝ) (u : S → L → Z → R → W) :
    (∑ z, ∑ s, ∑ r, ∑ τ, d z s τ * ∑ k, ‖Q r (u s τ z k)‖^2) =
      degreeEnergy d u := by
  rw [sum_comm, degreeEnergy]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm (f := fun τ z ↦ d z s τ * ∑ k, ‖u s τ z k‖^2)]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [← mul_sum, sum_comm]
  simp only [hQ.energy]

lemma leftPiece_weight {Q : S → W →ₗ[ℂ] W} (hQ : Resolution Q)
    (d : Z → S → L → ℝ) (u : S → L → Z → R → W) :
    (∑ p : Piece Z S T, ∑ τ, d p.1 p.2.1 τ * ∑ k, ‖leftPiece Q u p τ k‖^2) =
      degreeEnergy d u := by
  exact (collapse (fun z s _ τ ↦ d z s τ)
    (fun z s r τ k ↦ Q r (u s τ z k))).trans (collapse_seed hQ d u)

lemma rightPiece_weight {P : S → W →ₗ[ℂ] W} (hP : Resolution P)
    (e : Z → S → L → ℝ) (v : S → L → Z → R → W) :
    (∑ p : Piece Z S T, ∑ σ, e p.1 p.2.2.1 σ * ∑ k, ‖rightPiece P (fun _ ↦ v) p σ k‖^2) =
      degreeEnergy e v := by
  refine (collapse (fun z _ r σ ↦ e z r σ) (fun z s r σ k ↦ P s (v r σ z k))).trans ?_
  rw [← collapse_seed hP e v]
  exact sum_congr rfl fun z _ ↦ sum_comm

lemma leftPiece_energy {Q : S → W →ₗ[ℂ] W} (hQ : Resolution Q) (u : S → L → Z → R → W) :
    (∑ p : Piece Z S T, ∑ τ, ∑ k, ‖leftPiece Q u p τ k‖^2) = groupEnergy u := by
  simpa only [degreeEnergy, groupEnergy, one_mul] using leftPiece_weight hQ (fun _ _ _ ↦ 1) u

lemma rightPiece_energy (P : S → W →ₗ[ℂ] W) (v : S → S → L → Z → R → W) :
    (∑ p : Piece Z S T, ∑ σ, ∑ k, ‖rightPiece P v p σ k‖^2) = mergedEnergy P v := by
  have h := collapse (fun (_ : Z) (_ _ : S) (_ : L) ↦ (1:ℝ))
    (fun z s r σ k ↦ P s (v s r σ z k))
  simp only [one_mul] at h
  refine h.trans ?_
  rw [sum_comm, mergedEnergy]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm]

variable [DecidableEq L]

/-- An upper bound depending only on the left first seed and left second seed. -/
def LeftDegree (M : Z → S → S → Finset (L × L)) (d : Z → S → L → ℝ) : Prop :=
  ∀ z s r τ, (SignTest.degree (M z s r) Prod.fst τ : ℝ) ≤ d z s τ

def RightDegree (M : Z → S → S → Finset (L × L)) (e : Z → S → L → ℝ) : Prop :=
  ∀ z s r σ, (SignTest.degree (M z s r) Prod.snd σ : ℝ) ≤ e z r σ

lemma leftPiece_degree {Q : S → W →ₗ[ℂ] W} (hQ : Resolution Q)
    {M : Z → S → S → Finset (L × L)} {d : Z → S → L → ℝ} (hd : LeftDegree M d)
    (u : S → L → Z → R → W) :
    (∑ p : Piece Z S T, ∑ e ∈ pieceMask M p, ∑ k, ‖leftPiece Q u p e.1 k‖^2) ≤
      degreeEnergy d u := by
  rw [← leftPiece_weight hQ]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← SignTest.degree_weight (pieceMask M p) Prod.fst (fun τ ↦ ∑ k, ‖leftPiece Q u p τ k‖^2)]
  exact sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_right (hd p.1 p.2.1 p.2.2.1 τ)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma rightPiece_degree {P : S → W →ₗ[ℂ] W} (hP : Resolution P)
    {M : Z → S → S → Finset (L × L)} {e : Z → S → L → ℝ} (he : RightDegree M e)
    (v : S → L → Z → R → W) :
    (∑ p : Piece Z S T, ∑ a ∈ pieceMask M p, ∑ k, ‖rightPiece P (fun _ ↦ v) p a.2 k‖^2) ≤
      degreeEnergy e v := by
  rw [← rightPiece_weight hP]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← SignTest.degree_weight (pieceMask M p) Prod.snd
    (fun σ ↦ ∑ k, ‖rightPiece P (fun _ ↦ v) p σ k‖^2)]
  exact sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_right (he p.1 p.2.1 p.2.2.1 σ)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.leftPiece_degree
#print axioms ExplicitRIP.Frame.rightPiece_degree
#print axioms ExplicitRIP.Frame.rightPiece_energy
