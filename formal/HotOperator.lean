import DualMoments

/-!
# Exceptional rows have small unmodulated norm

The hypotheses in Scales are finite numerical comparisons. This file
combines the energy inverse, the actual affine-group witness and moment
tests on both sides, with no probabilistic or support restrictions.
-/

open Finset Real
open scoped ComplexConjugate Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

/-- N is the ambient cardinality, S the block size cap, M the minimum
affine test size, δ the squared gain after the one-sided layer loss,
K the inverse-energy parameter, t the average threshold, and L,R the
per-point moment constants of orders p+1,p+3. -/
structure Scales (p : ℕ) (N S M δ K t L R : ℝ) : Prop where
  cap : 1 ≤ S
  minsize : 0 ≤ M
  gain : 0 < δ
  small : δ ≤ 1
  energy : 0 < K
  cutoff : 0 ≤ t
  left : 0 ≤ L
  right : 0 ≤ R
  area : S^2 ≤ N * δ^2 * K
  test : M * K^23 * S ≤ N * δ
  gap : L * R * K^23 < δ * t^(p+3)

variable {p : ℕ} {N S M δ K t L R : ℝ}

/-- The inverse estimate puts both complementary dimensions above the
required minimum. -/
lemma Scales.primal_dual (h : Scales p N S M δ K t L R)
    {a b n w : ℝ} (hn : 0 < n) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (haS : a ≤ S) (hbS : b ≤ S)
    (hcard : n * w = N) (hsize : N * δ ≤ a * b)
    (hlo : a ≤ K^23 * n) (hhi : n ≤ K^23 * a) :
    M ≤ n ∧ M ≤ w := by
  have hS : 0 < S := zero_lt_one.trans_le h.cap
  have hk := pow_pos h.energy 23
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos hk hS)
    calc
      _ = M * K^23 * S := by ring
      _ ≤ a * b := h.test.trans hsize
      _ ≤ (K^23 * n) * S := mul_le_mul hlo hbS hb (mul_pos hk hn).le
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hn
    calc
      _ ≤ K^23 * a * M := mul_le_mul_of_nonneg_right hhi h.minsize
      _ ≤ K^23 * S * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haS hk.le) h.minsize
      _ = M * K^23 * S := by ring
      _ ≤ N := h.test.trans (mul_le_of_le_one_right
        (hcard ▸ mul_nonneg hn.le hw) h.small)
      _ = _ := hcard.symm

lemma Scales.exclude (h : Scales p N S M δ K t L R)
    {b m n : ℝ} (hN : 0 < N) (hn : 0 < n)
    (hprod : N * δ * n ≤ b * m^2 * K^23)
    (hupper : b * m^2 * t^(p+3) ≤ L * R * N * n) : False := by
  have hle : N * n * (δ * t^(p+3)) ≤ N * n * (L * R * K^23) := by
    calc
      _ = N * δ * n * t^(p+3) := by ring
      _ ≤ b * m^2 * K^23 * t^(p+3) :=
        mul_le_mul_of_nonneg_right hprod (pow_nonneg h.cutoff _)
      _ = b * m^2 * t^(p+3) * K^23 := by ring
      _ ≤ L * R * N * n * K^23 :=
        mul_le_mul_of_nonneg_right hupper (pow_pos h.energy _).le
      _ = _ := by ring
  exact (mul_lt_mul_of_pos_left h.gap (mul_pos hN hn)).not_ge hle

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
variable (Q : G →ₗ[ZMod 2] G →ₗ[ZMod 2] ZMod 2)
variable [Fintype G] [DecidableEq G]
variable {ι V : Type*} [Fintype ι] [Nonempty ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A rectangular block of the unmodulated Walsh transform between any
set of hot physical points and the entire right physical projection. -/
theorem hot_operator (hQ : Q.SeparatingLeft) (u : G → ι → V)
    (hu : ∀ x i, ‖u x i‖ = 1)
    (h : Scales p (Fintype.card G) S M δ K t L R)
    (hml : Moment u (p+1) M L) (hmr : Moment u (p+3) M R)
    (B : Finset (G × ι)) (hB : B.Nonempty) (hb : (B.card : ℝ) ≤ S)
    (f : G × ι → ℂ) (hf : ∀ r ∈ B, ‖f r‖ ≤ 1)
    (E : Finset G) (he : (E.card : ℝ) ≤ S)
    (hh : ∀ x ∈ E, hot Q u B f t x) :
    ‖restricted Q E (B.image Prod.fst)‖^2 < (1 + log S) * δ := by
  let Y := B.image Prod.fst
  by_contra! hlarge
  have hby : (Y.card : ℝ) ≤ B.card := Nat.cast_le.mpr card_image_le
  have hy := hby.trans hb
  have hs : 0 < S := zero_lt_one.trans_le h.cap
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hl : log E.card ≤ log S := by
    by_cases hE : E.Nonempty
    · exact log_le_log (Nat.cast_pos.mpr hE.card_pos) he
    simp [not_nonempty_iff_eq_empty.mp hE, log_nonneg h.cap]
  have hg : (1 + log E.card) * δ ≤ ‖restricted Q E Y‖^2 :=
    (mul_le_mul_of_nonneg_right (add_le_add_right hl _) h.gain.le).trans hlarge
  have ha : (E.card : ℝ) * Y.card ≤ (Fintype.card G : ℝ) * δ^2 * K :=
    (mul_le_mul he hy (Nat.cast_nonneg _) hs.le).trans ((sq S).ge.trans h.area)
  obtain ⟨A, hAE, _, hsize, _, H, v, _, hprod, hP, hlo, hhi⟩ :=
    inverse_of_opNorm Q hQ E Y δ K h.gain h.energy hg ha
  let P := A ∩ (pts H + {v})
  have haS : (A.card : ℝ) ≤ S := (Nat.cast_le.mpr (card_le_card hAE)).trans he
  obtain ⟨hleft, hright⟩ := h.primal_dual (pts_pos H)
    (pts_pos (rightAnn Q H)).le (Nat.cast_nonneg _) haS hy
    (ann_card Q hQ H) hsize hlo hhi
  have hupper := hot_affine Q hQ u hu B hB f hf h.cutoff h.left h.right
    hml hmr H v hleft hright P hP inter_subset_right
    (fun x hx ↦ hh x (hAE (mem_inter.mp hx).1))
  apply h.exclude (m := P.card) (b := B.card) hn (pts_pos H) _ hupper
  exact hprod.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hby (sq_nonneg _)) (pow_pos h.energy _).le)

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.hot_operator
