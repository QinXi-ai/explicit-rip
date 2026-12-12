import WeightedMaskIntegrate
import WeightedMaskNet

/-! # Splitting the finite tests into two square-root terms and an edge count -/

open Finset Real

namespace ExplicitRIP.SignTest
noncomputable section

/-- The four last arguments are squared energies, in the order U, U_d, V, V_e. -/
def maskBound (ℓ r n U Ud V Ve : ℝ) : ℝ :=
  ℓ * √(r/n) * (√U * √Ve + √Ud * √V) + √(ℓ/n) * (√Ud * √Ve)

private lemma sqrt_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a+b) ≤ √a + √b := by
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_sqrt ha, sq_sqrt hb]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

private lemma split_root {ℓ r n p s e d f : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r)
    (hn : 0 ≤ n) (hp : 0 ≤ p) (hs : 0 ≤ s) (he : 0 ≤ e) (hd : e ≤ d) (hf : e ≤ f) :
    (4/3:ℝ) * 256 * √(e/n*((p+s)*r+e*ℓ)) ≤
      512 * √(r/n) * (√p * √f + √d * √s) + 512 * √(ℓ/n) * e := by
  have ha : 0 ≤ r/n*(p*e) := by positivity
  have hb : 0 ≤ r/n*(e*s) := by positivity
  have hc : 0 ≤ ℓ/n*e^2 := by positivity
  have ht := (sqrt_sum (add_nonneg ha hb) hc).trans (add_le_add (sqrt_sum ha hb) le_rfl)
  rw [sqrt_mul (div_nonneg hr hn), sqrt_mul (div_nonneg hr hn), sqrt_mul hp, sqrt_mul he,
    sqrt_mul (div_nonneg hℓ hn), sqrt_sq he] at ht
  rw [show e/n*((p+s)*r+e*ℓ) = r/n*(p*e) + r/n*(e*s) + ℓ/n*e^2 by ring]
  have hm := mul_le_mul (by norm_num : (4/3:ℝ) * 256 ≤ 512) ht (sqrt_nonneg _) (by norm_num)
  refine hm.trans ?_
  rw [← mul_add, mul_add (512:ℝ), ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hf) (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hd) (sqrt_nonneg _))) (by positivity)) le_rfl

variable {I R N : Type} [Fintype I] [Fintype R] [Fintype N] [DecidableEq I]
variable {A : Finset (R → ℝ)} {ℓ : ℝ} {Z Y : N → I × R → ℝ}

lemma CrossTests.submask_bound (h : CrossTests A ℓ Z Y) (ha : BlockNet A)
    (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (M : Finset (I × I)) (P S : Finset I)
    {u v : I → R → ℝ} (hu : BlockBall u) (hv : BlockBall v) :
    |cross Z Y (submask M P S) u v| ≤
      512 * √((Fintype.card R:ℝ) / Fintype.card N) *
        (√(P.card:ℝ) * √(levelSize (degree M Prod.snd) S:ℝ) +
         √(levelSize (degree M Prod.fst) P:ℝ) * √(S.card:ℝ)) +
      512 * √(ℓ / Fintype.card N) * (submask M P S).card := by
  have hℓ' : 0 ≤ ℓ := by linarith [log_card_nonneg I]
  exact (h.unit ha P S _ (submask_subset M P S) hu hv).trans
    (split_root hℓ' (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_le.mpr (submask_left M P S))
      (Nat.cast_le.mpr (submask_right M P S)))

/-- Weighted sums of block inner products for fixed unit directions. -/
theorem CrossTests.weighted_directions (h : CrossTests A ℓ Z Y) (ha : BlockNet A)
    (hℓ : 1 + log (Fintype.card I:ℝ) ≤ ℓ)
    (M : Finset (I × I)) {u v : I → R → ℝ} (hu : BlockBall u) (hv : BlockBall v)
    (a b : I → ℝ) (ha' : ∀ i, 0 ≤ a i) (hb' : ∀ i, 0 ≤ b i) :
    |∑ e ∈ M, a e.1 * b e.2 * ∑ n, block Z e.1 (u e.1) n * block Y e.2 (v e.2) n| ≤
      1024 * maskBound ℓ (Fintype.card R) (Fintype.card N)
        (∑ i, (a i)^2) (∑ e ∈ M, (a e.1)^2) (∑ j, (b j)^2) (∑ e ∈ M, (b e.2)^2) := by
  let f (e : I × I) := ∑ n, block Z e.1 (u e.1) n * block Y e.2 (v e.2) n
  have he := weighted_edges M f
    (by positivity : 0 ≤ 512 * √((Fintype.card R:ℝ) / Fintype.card N))
    (by positivity : 0 ≤ 512 * √(ℓ / Fintype.card N)) hℓ
    (fun P S ↦ h.submask_bound ha hℓ M P S hu hv) a b ha' hb'
  refine he.trans ?_
  unfold maskBound
  have hp : 0 ≤ √(ℓ / Fintype.card N) *
      (√(∑ e ∈ M, (a e.1)^2) * √(∑ e ∈ M, (b e.2)^2)) := by positivity
  linarith only [hp]

end
end ExplicitRIP.SignTest

#print axioms ExplicitRIP.SignTest.CrossTests.weighted_directions
