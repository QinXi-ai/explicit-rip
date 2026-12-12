import AssemblyMiss

/-! # Summing bilinear estimates with different local energies -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Assembly
noncomputable section


variable {ι : Type*} {S : Finset ι}

theorem pair_sq {z : ι → ℂ} {a b : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i)
    (hb : ∀ i ∈ S, 0 ≤ b i) (h : ∀ i ∈ S, ‖z i‖^2 ≤ a i * b i) :
    ‖∑ i ∈ S, z i‖^2 ≤ (∑ i ∈ S, a i) * ∑ i ∈ S, b i := by
  have hf (i) (hi : i ∈ S) : ‖z i‖ ≤ Real.sqrt (a i) * Real.sqrt (b i) := by
    rw [← Real.sqrt_mul (ha i hi)]
    exact Real.le_sqrt_of_sq_le (h i hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (sum_le_sum hf)) 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (b i))).trans_eq ?_
  rw [sum_congr rfl (fun i hi ↦ Real.sq_sqrt (ha i hi)),
    sum_congr rfl (fun i hi ↦ Real.sq_sqrt (hb i hi))]

theorem nterms_sq (S : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ S, z i‖^2 ≤ S.card * ∑ i ∈ S, ‖z i‖^2 := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    pair_sq (S:=S) (z:=z) (a:=fun _ ↦ 1) (b:=fun i ↦ ‖z i‖^2)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by rw [one_mul])

theorem roots_sum {a b : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    (∑ i ∈ S, Real.sqrt (a i) * Real.sqrt (b i)) ≤
      Real.sqrt (∑ i ∈ S, a i) * Real.sqrt (∑ i ∈ S, b i) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (b i))).trans_eq ?_
  rw [sum_congr rfl (fun i hi ↦ Real.sq_sqrt (ha i hi)),
    sum_congr rfl (fun i hi ↦ Real.sq_sqrt (hb i hi))]

theorem pair_bound {z : ι → ℂ} {a b : ι → ℝ} (ha : ∀ i ∈ S, 0 ≤ a i)
    (hb : ∀ i ∈ S, 0 ≤ b i) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i ∈ S, ‖z i‖ ≤ C * Real.sqrt (a i) * Real.sqrt (b i)) :
    ‖∑ i ∈ S, z i‖ ≤ C * Real.sqrt (∑ i ∈ S, a i) * Real.sqrt (∑ i ∈ S, b i) := by
  refine ((norm_sum_le _ _).trans (sum_le_sum h)).trans ?_
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (roots_sum ha hb) hc

variable {I R X : Type*} [Fintype I] [Fintype R] [DecidableEq R] [Fintype X]

/-- One estimate for each meeting is sufficient. The right energy is
specified only for an entire line and for a Fourier value on that line. -/
theorem miss_form {N : I → Finset R} {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    {L A B V δ : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ A) (hb : 0 ≤ B) (hv : 0 ≤ V)
    (hN : ∀ i, ((N i).card:ℝ) ≤ L)
    (freq : I → X) (hi : ∀ r, Set.InjOn freq (incoming N r : Set I))
    (Y : R → X → ℝ) (hY : ∀ r x, 0 ≤ Y r x)
    (w n : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hp : ∀ r x, Y r x ≤ n r * V * w r) (hq : ∀ r, ∑ x, Y r x ≤ V * w r)
    (hc : ∀ r, L * A * mass N m r * n r ≤ δ)
    (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (z : I → R → ℂ)
    (hz : ∀ i, ∀ r ∈ N i, ‖z i r‖^2 ≤ u i * ((A * m i + B) * Y r (freq i))) :
    ‖∑ i, ∑ r ∈ N i, z i r‖^2 ≤ (∑ i, u i) * (V * (δ + L * B) * ∑ r, w r) := by
  have h₁ := miss_energy hm hL ha hb hv freq hi Y hY w n hw hp hq hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (sum_nonneg fun i _ ↦ hu i))
  rw [mul_sum _ _ L]
  have hn (i) (r) : 0 ≤ (A * m i + B) * Y r (freq i) :=
    mul_nonneg (add_nonneg (mul_nonneg ha (hm i)) hb) (hY _ _)
  refine pair_sq (fun i _ ↦ hu i)
    (fun _ _ ↦ mul_nonneg hL (sum_nonneg fun _ _ ↦ hn _ _)) ?_
  intro i _
  refine (nterms_sq (N i) (z i)).trans ?_
  refine (mul_le_mul (hN i) (sum_le_sum (hz i)) (sum_nonneg fun _ _ ↦ sq_nonneg _) hL).trans_eq ?_
  rw [← mul_sum]
  ring

end
end ExplicitRIP.Assembly

#print axioms ExplicitRIP.Assembly.pair_sq
#print axioms ExplicitRIP.Assembly.pair_bound
#print axioms ExplicitRIP.Assembly.miss_form
