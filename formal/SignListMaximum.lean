import SignListSupport

/-!
# Maximum restricted Euclidean norm

A list is a subset of the entire output index set, so its cardinality
is a total budget across all blocks. Testing the maximizing restriction
against its own output gives a supporting linear form.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {ι Y : Type} [Fintype ι] [Fintype Y]

def energy (A : Y → ι → ℝ) (σ : ι → Bool) (D : Finset Y) :=
  ∑ y ∈ D, (score (A y) σ)^2

private lemma has_max (A : Y → ι → ℝ) (K : ℕ) (σ : ι → Bool) :
    ∃ D : Finset Y, D.card ≤ K ∧ ∀ E : Finset Y, E.card ≤ K → energy A σ E ≤ energy A σ D := by
  let L := (univ : Finset Y).powerset.filter fun D ↦ D.card ≤ K
  have hL : L.Nonempty := ⟨∅,by simp [L]⟩
  obtain ⟨D,hD,h⟩ := L.exists_max_image (energy A σ) hL
  exact ⟨D,(mem_filter.mp hD).2,fun E hE ↦ h _ (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), hE⟩)⟩

noncomputable def maxNorm (A : Y → ι → ℝ) (K : ℕ) (σ : ι → Bool) :=
  √(energy A σ (Classical.choose (has_max A K σ)))

lemma maxNorm_nonneg (A : Y → ι → ℝ) (K : ℕ) (σ : ι → Bool) : 0 ≤ maxNorm A K σ :=
  sqrt_nonneg _

lemma maxNorm_spec (A : Y → ι → ℝ) (K : ℕ) (σ : ι → Bool) :
    (∃ D, D.card ≤ K ∧ energy A σ D = maxNorm A K σ ^ 2) ∧
    ∀ E : Finset Y, E.card ≤ K → energy A σ E ≤ maxNorm A K σ ^ 2 := by
  have h := Classical.choose_spec (has_max A K σ)
  unfold maxNorm
  rw [sq_sqrt (show 0 ≤ energy A σ (Classical.choose (has_max A K σ)) from
    sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact ⟨⟨_,h.1,rfl⟩,h.2⟩

/-- A contraction on the dual side, with arbitrary coordinate restrictions. -/
def DualBound (A : Y → ι → ℝ) : Prop :=
  ∀ (D : Finset Y) (b : Y → ℝ), (∑ i, (∑ y ∈ D, A y i * b y)^2) ≤ ∑ y ∈ D, b y^2

omit [Fintype Y] in
lemma score_dual (A : Y → ι → ℝ) (D : Finset Y) (b : Y → ℝ) (σ : ι → Bool) :
    score (fun i ↦ ∑ y ∈ D, A y i * b y) σ = ∑ y ∈ D, score (A y) σ * b y := by
  simp only [score, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem DualBound.supported {A : Y → ι → ℝ} (hA : DualBound A) (K : ℕ) :
    Supported (maxNorm A K) 1 := by
  intro σ
  let m := maxNorm A K σ
  by_cases hm : m = 0
  · refine ⟨fun _ ↦ 0,by simp,?_,?_⟩
    · simpa [score] using hm.symm
    · intro τ
      simpa [score] using maxNorm_nonneg A K τ
  have hp : 0 < m := (maxNorm_nonneg _ _ _).lt_of_ne (Ne.symm hm)
  obtain ⟨D,hD,hmax⟩ := (maxNorm_spec A K σ).1
  let b (y : Y) := score (A y) σ
  let z (i : ι) := ∑ y ∈ D, A y i * b y
  have hsq : ∑ y ∈ D, b y ^ 2 = m^2 := hmax
  refine ⟨fun i ↦ m⁻¹ * z i, ?_, ?_, ?_⟩
  · simp only [mul_pow, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (hA D b) (sq_nonneg _)).trans_eq ?_
    rw [hsq, ← mul_pow, inv_mul_cancel₀ hm]
  · rw [score_scale, show score z σ = m^2 by
      rw [score_dual A D b]
      simpa only [b, sq] using hsq]
    change m⁻¹ * m^2 = m
    rw [sq, inv_mul_cancel_left₀ hm]
  · intro τ
    rw [score_scale, inv_mul_le_iff₀ hp]
    have hτ := (maxNorm_spec A K τ).2 D hD
    have hs : (score z τ)^2 ≤ (m * maxNorm A K τ)^2 := by
      rw [score_dual A D b, mul_pow, mul_comm (m^2)]
      refine (sum_mul_sq_le_sq_mul_sq D _ b).trans ?_
      rw [hsq]
      exact mul_le_mul_of_nonneg_right hτ (sq_nonneg _)
    exact le_of_sq_le_sq hs (mul_nonneg hp.le (maxNorm_nonneg _ _ _))

/-- A single largest coordinate suffices to dominate the maximum
list norm. This estimate is used only for its expectation. -/
theorem maxNorm_coordinate [Nonempty Y] (A : Y → ι → ℝ) (K : ℕ) (σ : ι → Bool) :
    ∃ y, maxNorm A K σ ≤ √(K : ℝ) * |score (A y) σ| := by
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun y ↦ (score (A y) σ)^2) univ_nonempty
  obtain ⟨D,hD,he⟩ := (maxNorm_spec A K σ).1
  refine ⟨y, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [← he, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_abs]
  refine (sum_le_sum fun y' _ ↦ hy y' (mem_univ _)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hD) (sq_nonneg _)

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.DualBound.supported
#print axioms ExplicitRIP.SignList.maxNorm_coordinate

