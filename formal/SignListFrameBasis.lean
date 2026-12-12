import SignListFrameNorm

/-!
# The orthonormal directions within a batch

For a fixed batch, the scalar and first-seed factors together have
orthonormal columns indexed by position, first seed and insertion
column. The second-seed matrices act separately in these directions.
-/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

section Synthesis
variable {Y J : Type} [Fintype Y] [Fintype J] [DecidableEq J]

lemma synthesis_energy {A : Y → J → ℝ}
    (h : ∀ r t, (∑ y, A y r * A y t) = if r = t then 1 else 0) (v : J → ℂ) :
    (∑ y, ‖∑ j, (A y j : ℂ) * v j‖^2) = ∑ j, ‖v j‖^2 := by
  classical
  have hn := congrArg (fun x : ℝ ↦ x^2) (synth_norm h (WithLp.toLp 2 v))
  simpa only [EuclideanSpace.norm_sq_eq, synth_apply] using hn

end Synthesis

variable {B I H X T U N L R : Type}

def batchBasis (b : B × I → H → ℝ) (S : B × I → X → T → U → ℝ)
    (c : B) (y : H × T) (q : I × X × U) :=
  b (c,q.1) y.1 * S (c,q.1) q.2.1 y.2 q.2.2

theorem batch_basis_gram [Fintype H] [Fintype T] [DecidableEq X] [DecidableEq U] [DecidableEq I]
    {b : B × I → H → ℝ} {S : B × I → X → T → U → ℝ}
    (hb : ScalarFrame b) (hS : SeedData S) (c : B) (q r : I × X × U) :
    (∑ y, batchBasis b S c y q * batchBasis b S c y r) = if q = r then 1 else 0 := by
  obtain ⟨i,s,u⟩ := q
  obtain ⟨j,t,v⟩ := r
  have he :
      (∑ y, batchBasis b S c y (i,s,u) * batchBasis b S c y (j,t,v)) =
        (∑ h, b (c,i) h * b (c,j) h) * ∑ p, S (c,i) s p u * S (c,j) t p v := by
    rw [Fintype.sum_prod_type, sum_mul_sum]
    simp only [batchBasis]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [he]
  by_cases hi : i = j
  · subst j
    simp [hb.unit, hS.gram]
  · simp [hi, hb.orthogonal c i j hi]

/-- The vector of second-seed entries at one orthogonal direction. -/
def batchFiber (w : I → X → L → U × R → ℂ) (q : I × X × U) (j : L × R) :=
  w q.1 q.2.1 j.1 (q.2.2,j.2)

variable [Fintype I] [Fintype X] [Fintype L] [Fintype U] [Fintype R]

def batchAction (b : B × I → H → ℝ) (S : B × I → X → T → U → ℝ)
    (C : B × I → N → L × R → ℝ) (c : B) (w : I → X → L → U × R → ℂ)
    (z : H × T × N) :=
  ∑ i, ∑ s, ∑ τ, frameAction b S C (c,i) s τ (w i s τ) z

lemma batch_input_energy (w : I → X → L → U × R → ℂ) :
    (∑ q, ∑ j, ‖batchFiber w q j‖^2) = ∑ i, ∑ s, ∑ τ, ∑ j, ‖w i s τ j‖^2 := by
  simp only [Fintype.sum_prod_type, batchFiber]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm

lemma batch_action_factor (b : B × I → H → ℝ) (S : B × I → X → T → U → ℝ)
    (C : B × I → N → L × R → ℝ) (c : B) (w : I → X → L → U × R → ℂ)
    (h : H) (p : T) (n : N) :
    batchAction b S C c w (h,p,n) =
      ∑ q, (batchBasis b S c (h,p) q : ℂ) * cmv (C (c,q.1)) (batchFiber w q) n := by
  simp only [batchAction,frameAction,frameEntry,Fintype.sum_prod_type,
    batchBasis,batchFiber,cmv,mul_sum,Complex.ofReal_mul,mul_assoc]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_comm

variable [Fintype H] [Fintype T] [Fintype N] [DecidableEq X] [DecidableEq U]
variable {b : B × I → H → ℝ} {S : B × I → X → T → U → ℝ}

/-- Exact reduction to a direct sum of complete second-seed matrices. -/
theorem batch_energy (hb : ScalarFrame b) (hS : SeedData S)
    (C : B × I → N → L × R → ℝ) (c : B) (w : I → X → L → U × R → ℂ) :
    (∑ z, ‖batchAction b S C c w z‖^2) =
      ∑ q, ∑ n, ‖cmv (C (c,q.1)) (batchFiber w q) n‖^2 := by
  classical
  have he (n : N) : (∑ h, ∑ p, ‖batchAction b S C c w (h,p,n)‖^2) =
      ∑ q, ‖cmv (C (c,q.1)) (batchFiber w q) n‖^2 := by
    have hs := synthesis_energy (batch_basis_gram hb hS c)
      (fun q ↦ cmv (C (c,q.1)) (batchFiber w q) n)
    rw [Fintype.sum_prod_type] at hs
    simpa only [batch_action_factor] using hs
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := T) (α₂ := N)]
  conv_rhs => rw [sum_comm]
  simp_rw [← he]
  rw [sum_comm (s := (univ : Finset N))]
  exact sum_congr rfl fun _ _ ↦ sum_comm

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.batch_basis_gram
#print axioms ExplicitRIP.SignList.batch_energy

