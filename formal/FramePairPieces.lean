import FramePairResolve

/-! # A direct sum of masked second-seed pairings -/

open Finset
open scoped ComplexConjugate

namespace ExplicitRIP.Frame
noncomputable section

variable {S L Z T R N : Type} [Fintype T] [Fintype S] [Fintype Z]
variable [Fintype R] [Fintype N]

local notation "W" => EuclideanSpace ℂ T

/-- The common coordinate, the left and right first seeds, and one scalar
coordinate of the ambient first-seed space. -/
abbrev Piece (Z S T : Type) := Z × S × S × T

def pieceMask (M : Z → S → S → Finset (L × L)) (p : Piece Z S T) :=
  M p.1 p.2.1 p.2.2.1

def leftPiece (Q : S → W →ₗ[ℂ] W) (u : S → L → Z → R → W)
    (p : Piece Z S T) (τ : L) (k : R) : ℂ :=
  Q p.2.2.1 (u p.2.1 τ p.1 k) p.2.2.2

def rightPiece (P : S → W →ₗ[ℂ] W) (v : S → S → L → Z → R → W)
    (p : Piece Z S T) (σ : L) (k : R) : ℂ :=
  P p.2.1 (v p.2.1 p.2.2.1 σ p.1 k) p.2.2.2

omit [Fintype N] in
lemma blockVector_apply (C : N → L × R → ℝ) (τ : L) (u : R → W) (n : N) (x : T) :
    blockVector C τ u n x = SignTest.cblock C τ (fun k ↦ u k x) n := by
  simp only [blockVector, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    SignTest.cblock]

lemma pairBlock_coordinates (C D : N → L × R → ℝ) (τ σ : L) (u v : R → W) :
    pairBlock C D τ σ u v =
      ∑ x, ∑ n, conj (SignTest.cblock C τ (fun k ↦ u k x) n) *
        SignTest.cblock D σ (fun k ↦ v k x) n := by
  rw [pairBlock, sum_comm (f := fun x n ↦ conj (SignTest.cblock C τ (fun k ↦ u k x) n) *
    SignTest.cblock D σ (fun k ↦ v k x) n)]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine sum_congr rfl fun x _ ↦ ?_
  change blockVector D σ v n x * conj (blockVector C τ u n x) = _
  rw [blockVector_apply, blockVector_apply, mul_comm]

/-- This exact decomposition applies also when the source depends on the first
target seed, as in the merged term. -/
theorem pairForm_pieces {P Q : S → W →ₗ[ℂ] W} (hP : Resolution P) (hQ : Resolution Q)
    (hc : ∀ s r, Function.Commute (P s) (Q r))
    (b : ℂ) (C D : N → L × R → ℝ) (M : Z → S → S → Finset (L × L))
    {u : S → L → Z → R → W} {v : S → S → L → Z → R → W}
    (hu : InSeed P u) (hv : ∀ s, InSeed Q (v s)) :
    pairForm b C D M u v =
      b * ∑ p : Piece Z S T,
        SignTest.ccross C D (pieceMask M p) (leftPiece Q u p) (rightPiece P v p) := by
  simp only [pairForm, Fintype.sum_prod_type, SignTest.ccross, pieceMask]
  congr 1
  refine sum_congr rfl fun z _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ ?_
  rw [sum_comm (s := univ) (t := M z s r)]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [pairBlock_resolve (hP.projector s) (hQ.projector r) (hc s r) C D e.1 e.2
    (hu s e.1 z) (hv s r e.2 z), pairBlock_coordinates]
  rfl

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.pairForm_pieces
