import AssemblyProjection

/-! # Charging the two terms of the missed-line estimate -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section


variable {I R X : Type*} [Fintype I] [Fintype R] [DecidableEq R] [Fintype X]

def incoming (N : I → Finset R) (r : R) : Finset I := univ.filter fun i ↦ r ∈ N i

def mass (N : I → Finset R) (m : I → ℝ) (r : R) : ℝ :=
  ∑ i ∈ incoming N r, m i

lemma sum_incoming (N : I → Finset R) (f : I → R → ℝ) :
    ∑ i, ∑ r ∈ N i, f i r = ∑ r, ∑ i ∈ incoming N r, f i r := by
  simp only [incoming, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ by rw [← sum_filter]; simp

omit [Fintype R] in
lemma mass_nonneg (N : I → Finset R) {m : I → ℝ} (hm : ∀ i, 0 ≤ m i) (r : R) :
    0 ≤ mass N m r := sum_nonneg fun i _ ↦ hm i

theorem mass_sum {N : I → Finset R} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i) {L : ℝ}
    (hL : ∀ i, ((N i).card:ℝ) ≤ L) :
    ∑ r, mass N m r ≤ L * ∑ i, m i := by
  unfold mass
  rw [← sum_incoming N (fun i _ ↦ m i), mul_sum]
  simp only [sum_const, nsmul_eq_mul]
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hL i) (hm i)

omit [Fintype R] in
lemma mass_mono {N N' : I → Finset R} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (h : ∀ i, N i ⊆ N' i) (r : R) : mass N m r ≤ mass N' m r :=
  sum_le_sum_of_subset_of_nonneg
    (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩)
    (fun i _ _ ↦ hm i)

omit [Fintype R] in
/-- For a fixed source line, distinct matched target lines use distinct
frequencies. This is why the additive term only costs the total energy. -/
theorem sum_matched {N : I → Finset R} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (r : R) (freq : I → X) (hi : Set.InjOn freq (incoming N r : Set I))
    (Y : X → ℝ) (hY : ∀ x, 0 ≤ Y x) {p q : ℝ}
    (hp : ∀ x, Y x ≤ p) (hq : ∑ x, Y x ≤ q) :
    ∑ i ∈ incoming N r, (A * m i + B) * Y (freq i) ≤
      A * mass N m r * p + B * q := by
  have htot : ∑ i ∈ incoming N r, Y (freq i) ≤ q := by
    rw [← sum_image hi]
    exact (sum_le_univ_sum_of_nonneg hY).trans hq
  simp only [add_mul, sum_add_distrib]
  apply add_le_add
  · unfold mass
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hp _) (mul_nonneg ha (hm _))
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left htot hb

/-- Bound the total cost by per-line input energies after marking. -/
theorem miss_energy {N : I → Finset R} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    {L A B V δ : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (freq : I → X) (hi : ∀ r, Set.InjOn freq (incoming N r : Set I))
    (Y : R → X → ℝ) (hY : ∀ r x, 0 ≤ Y r x)
    (w n : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hp : ∀ r x, Y r x ≤ n r * V * w r) (hq : ∀ r, ∑ x, Y r x ≤ V * w r)
    (hc : ∀ r, L * A * mass N m r * n r ≤ δ) :
    L * (∑ i, ∑ r ∈ N i, (A * m i + B) * Y r (freq i)) ≤
      V * (δ + L * B) * ∑ r, w r := by
  rw [sum_incoming, mul_sum, mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  refine (mul_le_mul_of_nonneg_left
    (sum_matched hm ha hb r freq (hi r) (Y r) (hY r) (hp r) (hq r)) hL).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (hc r) (mul_nonneg hv (hw r))]

/-- Budget across one class pair before the line marking. -/
theorem miss_budget {N : I → Finset R} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    {L A q k : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hN : ∀ i, ((N i).card:ℝ) ≤ L) (hk : ∑ i, m i ≤ k) :
    ∑ r, L * A * mass N m r / q ≤ L^2 * A * k / q := by
  rw [← sum_div, ← mul_sum]
  apply div_le_div_of_nonneg_right _ hq
  exact (mul_le_mul_of_nonneg_left ((mass_sum hm hN).trans (mul_le_mul_of_nonneg_left hk hL))
    (mul_nonneg hL ha)).trans_eq (by ring)

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.mass_sum
#print axioms ExplicitRIP.Assembly.sum_matched
#print axioms ExplicitRIP.Assembly.miss_energy
#print axioms ExplicitRIP.Assembly.miss_budget
