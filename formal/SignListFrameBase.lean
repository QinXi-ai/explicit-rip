import SignListRange
import FrameScalar
import FramePairPieces
import SignTestFamily

/-!
# The three real factors of a frame column

T is the common row index of the first-seed matrices. In the tensor
construction it is B → X. The column index of each class is U × R.
-/

open Finset Real ExplicitRIP.Frame ExplicitRIP.SignTest
open scoped ComplexConjugate

namespace ExplicitRIP.SignList
noncomputable section

variable {B I H X T U N L R : Type}

structure SeedData [Fintype T] [DecidableEq X] [DecidableEq U]
    (S : B × I → X → T → U → ℝ) : Prop where
  flat : ∀ a s p r, (Fintype.card T : ℝ) * (S a s p r)^2 = 1
  gram : ∀ a s t r v, (∑ p, S a s p r * S a t p v) =
    if s = t ∧ r = v then 1 else 0

theorem FlatOrthogonal.seed_data [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    [DecidableEq U] {W : X → X → ℝ} (hW : FlatOrthogonal W)
    (e : ∀ b : B, U ≃ Other b X) (σ : I × X → Bool) :
    SeedData (seedEntry e W σ) := ⟨hW.seed_flat e σ,hW.seed_gram e σ⟩

theorem FlatOrthogonal.resolution [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
    {W : X → X → ℝ} (hW : FlatOrthogonal W) (σ : I × X → Bool) (a : B × I) :
    Resolution (seedProj W σ a) := ⟨hW.seed_projector σ a,hW.seed_energy σ a⟩

/-- Actual entries of the auxiliary matrix for a class (a,s,τ). -/
def frameEntry (b : B × I → H → ℝ) (S : B × I → X → T → U → ℝ)
    (C : B × I → N → L × R → ℝ) (a : B × I) (s : X) (τ : L)
    (z : H × T × N) (j : U × R) : ℂ :=
  ((b a z.1 * S a s z.2.1 j.1 * C a z.2.2 (τ,j.2) : ℝ) : ℂ)

def frameAction [Fintype U] [Fintype R] (b : B × I → H → ℝ)
    (S : B × I → X → T → U → ℝ) (C : B × I → N → L × R → ℝ)
    (a : B × I) (s : X) (τ : L) (v : U × R → ℂ) (z : H × T × N) :=
  ∑ j, frameEntry b S C a s τ z j * v j

def frameGram [Fintype H] [Fintype T] [Fintype N] (b : B × I → H → ℝ)
    (S : B × I → X → T → U → ℝ) (C : B × I → N → L × R → ℝ)
    (a : B × I) (s : X) (τ : L) (g : B × I) (t : X) (υ : L) (j k : U × R) :=
  ∑ z, conj (frameEntry b S C a s τ z j) * frameEntry b S C g t υ z k

variable [Fintype H] [Fintype T] [Fintype N]
variable {b : B × I → H → ℝ} {S : B × I → X → T → U → ℝ}
variable {C : B × I → N → L × R → ℝ}

/-- Factorization of each entry of the class cross Gram matrix. -/
theorem frame_gram_factor (b : B × I → H → ℝ) (S : B × I → X → T → U → ℝ)
    (C : B × I → N → L × R → ℝ) (a : B × I) (s : X) (τ : L)
    (g : B × I) (t : X) (υ : L) (j k : U × R) :
    frameGram b S C a s τ g t υ j k =
      inner ℂ (scalarColumn b a) (scalarColumn b g) *
      (↑(∑ p, S a s p j.1 * S g t p k.1) : ℂ) *
      (↑(∑ n, C a n (τ,j.2) * C g n (υ,k.2)) : ℂ) := by
  rw [scalarColumn_inner]
  simp only [frameGram, frameEntry, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  congr 1
  conv_rhs => rw [mul_assoc, sum_mul_sum, sum_mul_sum]
  simp only [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

variable [DecidableEq X] [DecidableEq U] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

omit [Fintype H] [Fintype N] in
lemma SeedData.entry_abs (hS : SeedData S) (a : B × I) (s : X) (p : T) (r : U) :
    |S a s p r| = (√(Fintype.card T : ℝ))⁻¹ := by
  let : Nonempty T := ⟨p⟩
  have ht : 0 < (Fintype.card T : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, inv_pow, sq_sqrt ht.le]
  apply mul_left_cancel₀ ht.ne'
  rw [hS.flat, mul_inv_cancel₀ ht.ne']

theorem frame_entry_abs {ℓ : ℝ} (hb : ScalarFrame b) (hS : SeedData S) (hC : FamilyTests ℓ C)
    (a : B × I) (s : X) (τ : L) (z : H × T × N) (j : U × R) :
    ‖frameEntry b S C a s τ z j‖ = (√(Fintype.card (H × T × N) : ℝ))⁻¹ := by
  have ha : |b a z.1| = (√(Fintype.card H : ℝ))⁻¹ := by
    rcases hb.flat a z.1 with h|h <;> rw [h] <;> simp
  rw [frameEntry, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    ha, hS.entry_abs, hC.entry_abs]
  simp only [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    one_div, mul_inv, mul_assoc]

theorem frame_entry_sign {ℓ : ℝ} (hb : ScalarFrame b) (hS : SeedData S) (hC : FamilyTests ℓ C)
    (a : B × I) (s : X) (τ : L) (z : H × T × N) (j : U × R) :
    let d := (√(Fintype.card (H × T × N) : ℝ))⁻¹
    frameEntry b S C a s τ z j = (d : ℂ) ∨ frameEntry b S C a s τ z j = -(d : ℂ) := by
  have h := frame_entry_abs hb hS hC a s τ z j
  rw [frameEntry, Complex.norm_real, Real.norm_eq_abs] at h
  unfold frameEntry
  rcases le_total 0 (b a z.1 * S a s z.2.1 j.1 * C a z.2.2 (τ,j.2)) with hp | hp
  · exact Or.inl (congrArg Complex.ofReal ((abs_of_nonneg hp).symm.trans h))
  · rw [abs_of_nonpos hp] at h
    exact Or.inr (by rw [neg_eq_iff_eq_neg.mp h, Complex.ofReal_neg])

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.FlatOrthogonal.seed_data
#print axioms ExplicitRIP.SignList.FlatOrthogonal.resolution
#print axioms ExplicitRIP.SignList.frame_gram_factor
#print axioms ExplicitRIP.SignList.frame_entry_sign

