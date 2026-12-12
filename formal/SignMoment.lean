import DualMoments

/-!
# Moments of modulated flat columns

Only the parity biases on the tested sets are used. We retain the precise
pairing constant for the unbiased term. An expansion one factor at a time
keeps track of the set S of coordinates that currently have odd multiplicity.
At degree zero, a nonempty S contributes only the bias error.
-/

open Finset Real
open scoped ComplexConjugate Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

variable {G ι : Type*}

/-- The number (2s-1)!! of pairings of 2s positions, including the empty pairing. -/
def oddPairings : ℕ → ℕ
  | 0 => 1
  | s+1 => (2*s+1) * oddPairings s

/-- The extra one absorbs a bias of at most T⁻ˢ. -/
def signMomentConst (s : ℕ) : ℝ := (oddPairings s : ℝ) + 1

lemma signMomentConst_nonneg (s : ℕ) : 0 ≤ signMomentConst s := by
  unfold signMomentConst
  positivity

/- With k factors still to expand and m outstanding odd coordinates, one
can close one of the m coordinates or open a fresh one. -/
private def pairCount : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | k+1, m => m * pairCount k (m-1) + pairCount k (m+1)

private lemma pairCount_succ (k m : ℕ) :
    pairCount (k+1) (m+1) = (k+1) * pairCount k m := by
  induction k generalizing m with
  | zero =>
    cases m <;> simp [pairCount]
  | succ k ih =>
    rw [pairCount, Nat.add_sub_cancel, ih (m+1)]
    have h : m * pairCount (k+1) m = (k+1) * (m * pairCount k (m-1)) := by
      cases m with
      | zero => simp
      | succ m => rw [ih, Nat.succ_sub_one]; ring
    rw [add_mul, h, one_mul, pairCount]
    ring

private lemma pairCount_even (s : ℕ) : pairCount (2*s) 0 = oddPairings s := by
  induction s with
  | zero => simp [pairCount, oddPairings]
  | succ s ih =>
    rw [Nat.mul_succ, pairCount, zero_mul, zero_add, pairCount_succ, ih, oddPairings]

private def toggle [DecidableEq ι] (S : Finset ι) (i : ι) : Finset ι :=
  if i ∈ S then S.erase i else insert i S

private lemma card_toggle [DecidableEq ι] (S : Finset ι) (i : ι) :
    (toggle S i).card ≤ S.card + 1 := by
  by_cases hi : i ∈ S
  · rw [toggle, ite_eq_left hi, card_erase_of_mem hi]
    omega
  · rw [toggle, ite_eq_right hi, card_insert_of_notMem hi]

private lemma prod_toggle [DecidableEq ι] (S : Finset ι) (i : ι)
    (e : ι → ℝ) (he : (e i)^2 = 1) :
    (∏ j ∈ toggle S i, e j) = (∏ j ∈ S, e j) * e i := by
  by_cases hi : i ∈ S
  · rw [toggle, ite_eq_left hi, ← mul_prod_erase S e hi, mul_comm (e i * _),
      ← mul_assoc, ← sq, he, one_mul]
  · rw [toggle, ite_eq_right hi, prod_insert hi, mul_comm]

private def pairWeight (r : ι → ℝ) (k : ℕ) (S : Finset ι) : ℝ :=
  (pairCount k S.card : ℝ) * ∏ i ∈ S, r i

/-- Opening a coordinate costs at most the squared ℓ² norm, while closing
one cancels its factor in the product, without dividing by that factor. -/
private lemma pairWeight_step [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hr₂ : ∑ i, r i ^ 2 ≤ 1)
    (k : ℕ) (S : Finset ι) :
    ∑ i, r i * pairWeight r k (toggle S i) ≤ pairWeight r (k+1) S := by
  let P := ∏ j ∈ S, r j
  let b := (pairCount k (S.card+1) : ℝ) * P
  have hb : 0 ≤ b := mul_nonneg (by positivity) (prod_nonneg fun j _ ↦ hr j)
  have hclose : ∑ i ∈ S, r i * pairWeight r k (toggle S i) =
      (S.card : ℝ) * ((pairCount k (S.card-1) : ℝ) * P) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [pairWeight, toggle, ite_eq_left hi, card_erase_of_mem hi, mul_left_comm,
      mul_prod_erase S r hi]
  have hopen : ∑ i ∈ Sᶜ, r i * pairWeight r k (toggle S i) ≤ b := by
    calc
      _ = ∑ i ∈ Sᶜ, r i ^ 2 * b := by
        refine sum_congr rfl fun i hi ↦ ?_
        have hn := mem_compl.mp hi
        rw [pairWeight, toggle, ite_eq_right hn, card_insert_of_notMem hn, prod_insert hn]
        dsimp [b, P]
        ring
      _ ≤ b := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left hb
          ((sum_le_univ_sum_of_nonneg (s := Sᶜ) (fun i ↦ sq_nonneg (r i))).trans hr₂)
  rw [← sum_add_sum_compl S, hclose]
  apply (add_le_add_right hopen _).trans_eq
  simp only [pairWeight, pairCount, Nat.cast_add, Nat.cast_mul, b, P]
  ring

/-- Multiplying by a new factor while conjugating the previous product
alternates the factors. At even degrees this is a power of a norm. -/
private def alternating : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k+1, z => z * conj (alternating k z)

private lemma alternating_even (s : ℕ) (z : ℂ) :
    alternating (2*s) z = ((‖z‖^(2*s) : ℝ) : ℂ) := by
  induction s with
  | zero => simp [alternating]
  | succ s ih =>
    rw [Nat.mul_succ, alternating, alternating, map_mul, starRingEnd_self_apply,
      ← mul_assoc, Complex.mul_conj', ih, pow_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_pow, mul_comm]

private def twist [Fintype ι] (A : Finset G) (ε : G → ι → ℝ)
    (a : ι → ℂ) (k : ℕ) (S : Finset ι) : ℂ :=
  ∑ x ∈ A, ((∏ j ∈ S, ε x j : ℝ) : ℂ) * alternating k (∑ i, (ε x i : ℂ) * a i)

private lemma twist_succ [Fintype ι] [DecidableEq ι] (A : Finset G) (ε : G → ι → ℝ)
    (hε : ∀ x i, (ε x i)^2 = 1) (a : ι → ℂ) (k : ℕ) (S : Finset ι) :
    twist A ε a (k+1) S = ∑ i, a i * conj (twist A ε a k (toggle S i)) := by
  simp only [twist, alternating, sum_mul, mul_sum, map_sum, map_mul, Complex.conj_ofReal]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦ ?_
  rw [prod_toggle S i (ε x) (hε x i), Complex.ofReal_mul]
  ring

private lemma twist_bound [Fintype ι]
    (A : Finset G) (ε : G → ι → ℝ) (hε : ∀ x i, (ε x i)^2 = 1)
    {d : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ S : Finset ι, S.Nonempty → S.card ≤ d →
      |∑ x ∈ A, ∏ i ∈ S, ε x i| ≤ δ * (A.card : ℝ))
    (a : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hr₂ : ∑ i, r i ^ 2 ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i, ‖a i‖ = R * r i)
    (k : ℕ) (S : Finset ι) (hk : k + S.card ≤ d) :
    ‖twist A ε a k S‖ ≤ (A.card : ℝ) *
      (δ * (∑ i, ‖a i‖)^k + R^k * pairWeight r k S) := by
  classical
  induction k generalizing S with
  | zero =>
    simp only [twist, alternating, mul_one, ← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_eq_abs, pow_zero, one_mul]
    by_cases hs : S.Nonempty
    · have hn := hs.card_pos.ne'
      simp only [pairWeight, pairCount, ite_eq_right hn, Nat.cast_zero, zero_mul, add_zero]
      rw [mul_comm]
      exact hb S hs (by omega)
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp only [prod_empty, sum_const, nsmul_eq_mul, mul_one, Nat.abs_cast,
        pairWeight, card_empty, pairCount, ite_true, Nat.cast_one]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
  | succ k ih =>
    let w (i : ι) := pairWeight r k (toggle S i)
    let L := ∑ i, ‖a i‖
    rw [twist_succ A ε hε a k S]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, ‖a i‖ * (A.card * (δ * L^k + R^k * w i)) := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, Complex.norm_conj]
        have hcard := card_toggle S i
        exact mul_le_mul_of_nonneg_left (ih (toggle S i) (by omega)) (norm_nonneg _)
      _ = ∑ i, (‖a i‖ * (A.card * δ * L^k) +
            r i * w i * (A.card * R^(k+1))) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [ha i, pow_succ]
        ring
      _ = A.card * (δ * L^(k+1) + R^(k+1) * ∑ i, r i * w i) := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, pow_succ L]
        dsimp [L]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left (pairWeight_step r hr hr₂ k S)
          (pow_nonneg hR _)) _) (by positivity)

/-- A complex Khintchine moment inequality with an additive parity-bias
error. It holds on an arbitrary finite set, with no independence hypothesis. -/
theorem sign_sum_moment [Fintype ι] (A : Finset G) (ε : G → ι → ℝ)
    (hε : ∀ x i, (ε x i)^2 = 1) {s d : ℕ} {δ : ℝ} (hs : 2*s ≤ d) (hδ : 0 ≤ δ)
    (hb : ∀ S : Finset ι, S.Nonempty → S.card ≤ d →
      |∑ x ∈ A, ∏ i ∈ S, ε x i| ≤ δ * (A.card : ℝ)) (a : ι → ℂ) :
    ∑ x ∈ A, ‖∑ i, (ε x i : ℂ) * a i‖^(2*s) ≤
      A.card * (δ * (∑ i, ‖a i‖)^(2*s) +
        (∑ i, ‖a i‖^2)^s * (oddPairings s : ℝ)) := by
  let R := √(∑ i, ‖a i‖^2)
  let r (i : ι) := ‖a i‖ / R
  have hR : 0 ≤ R := sqrt_nonneg _
  have hR₂ : R^2 = ∑ i, ‖a i‖^2 := sq_sqrt (by positivity)
  have hr (i : ι) : 0 ≤ r i := div_nonneg (norm_nonneg _) hR
  have hr₂ : ∑ i, r i ^ 2 ≤ 1 := by
    simp only [r, div_pow, ← sum_div, ← hR₂]
    exact div_self_le_one _
  have ha (i : ι) : ‖a i‖ = R * r i := by
    by_cases hz : R = 0
    · have hi := single_le_sum (s := univ) (f := fun j ↦ ‖a j‖^2)
        (fun j _ ↦ sq_nonneg _) (mem_univ i)
      rw [← hR₂, hz, zero_pow (by decide : 2 ≠ 0)] at hi
      rw [hz, zero_mul, ← sq_eq_zero_iff]
      exact le_antisymm hi (sq_nonneg _)
    · exact (mul_div_cancel₀ _ hz).symm
  have h := twist_bound A ε hε hδ hb a r hr hr₂ R hR ha (2*s) ∅ (by simpa)
  simp only [twist, prod_empty, Complex.ofReal_one, one_mul, alternating_even,
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _),
    pairWeight, card_empty, pairCount_even, mul_one, pow_mul R, hR₂] at h
  exact h

variable [Fintype ι]

/-- Coordinatewise sign modulation of a family of columns. -/
def signColumns (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι) (x : G) (l : ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ (ε x i : ℂ) * w l i

lemma signColumns_inner (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι)
    (hε : ∀ x i, (ε x i)^2 = 1) (x : G) (l j : ι) :
    inner ℂ (signColumns ε w x l) (signColumns ε w x j) = inner ℂ (w l) (w j) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases sq_eq_one_iff.mp (hε x i) with hi | hi <;> simp [signColumns, hi]

lemma signColumns_orthonormal (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι)
    (hε : ∀ x i, (ε x i)^2 = 1) (hw : Orthonormal ℂ w) (x : G) :
    Orthonormal ℂ (signColumns ε w x) := by
  classical
  rw [orthonormal_iff_ite]
  exact fun l j ↦ (signColumns_inner ε w hε x l j).trans (orthonormal_iff_ite.mp hw l j)

lemma signColumns_norm [Nonempty ι] (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι)
    (hε : ∀ x i, (ε x i)^2 = 1) (hw : ∀ l i, ‖w l i‖ = (√(Fintype.card ι : ℝ))⁻¹)
    (x : G) (l : ι) : ‖signColumns ε w x l‖ = 1 := by
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  have h (i : ι) : ‖(signColumns ε w x l) i‖ = (√(Fintype.card ι : ℝ))⁻¹ := by
    rcases sq_eq_one_iff.mp (hε x i) with hi | hi <;> simp [signColumns, hi, hw]
  simp only [h, inv_pow, sq_sqrt hc.le, sum_const, card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hc.ne']

private lemma inner_signColumns (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι)
    (x : G) (l : ι) (z : EuclideanSpace ℂ ι) :
    inner ℂ (signColumns ε w x l) z = ∑ i, (ε x i : ℂ) * (conj (w l i) * z i) := by
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [signColumns, PiLp.toLp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- For a single flat column the bias costs only δ times the test norm
to the given power. Cauchy–Schwarz cancels its normalization exactly. -/
theorem sign_column_moment [Nonempty ι] (A : Finset G) (ε : G → ι → ℝ)
    (w : ι → EuclideanSpace ℂ ι) (hε : ∀ x i, (ε x i)^2 = 1)
    (hw : ∀ l i, ‖w l i‖ = (√(Fintype.card ι : ℝ))⁻¹)
    {s d : ℕ} {δ : ℝ} (hs : 2*s ≤ d) (hδ : 0 ≤ δ)
    (hb : ∀ S : Finset ι, S.Nonempty → S.card ≤ d →
      |∑ x ∈ A, ∏ i ∈ S, ε x i| ≤ δ * (A.card : ℝ)) (l : ι) (z : EuclideanSpace ℂ ι) :
    ∑ x ∈ A, ‖inner ℂ (signColumns ε w x l) z‖^(2*s) ≤
      A.card * (δ + (oddPairings s : ℝ) / (Fintype.card ι : ℝ)^s) * ‖z‖^(2*s) := by
  let a (i : ι) := conj (w l i) * z i
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∑ i, ‖a i‖^2 = (Fintype.card ι : ℝ)⁻¹ * ‖z‖^2 := by
    simp only [a, norm_mul, Complex.norm_conj, hw, mul_pow, inv_pow, sq_sqrt hc.le,
      ← mul_sum, EuclideanSpace.norm_sq_eq]
  have hL : (∑ i, ‖a i‖)^2 ≤ ‖z‖^2 := by
    have h := power_sum_le univ (fun i ↦ ‖a i‖) (fun _ _ ↦ norm_nonneg _) 1
    rw [pow_one, card_univ, ha, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h
    exact h
  have hL' : (∑ i, ‖a i‖)^(2*s) ≤ ‖z‖^(2*s) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hL s
  simp only [inner_signColumns]
  apply (sign_sum_moment A ε hε hs hδ hb a).trans
  apply (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hL' hδ) _) (Nat.cast_nonneg A.card)).trans_eq
  rw [ha, mul_pow, inv_pow, ← pow_mul, div_eq_mul_inv]
  ring

private lemma scale_moment {m t z δ : ℝ} {s : ℕ}
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hz : 0 ≤ z) (hδs : δ ≤ (t^s)⁻¹) :
    t * (m * (δ + (oddPairings s : ℝ) / t^s) * z) ≤
      signMomentConst s * t / t^s * m * z := by
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add_left hδs _) hm) hz) ht).trans_eq
  unfold signMomentConst
  simp only [div_eq_mul_inv]
  ring

/-- Sum the single-column estimate over the entire modulation table. -/
theorem sign_table_moment [Nonempty ι] (A : Finset G)
    (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι)
    (hε : ∀ x i, (ε x i)^2 = 1) (hw : ∀ l i, ‖w l i‖ = (√(Fintype.card ι : ℝ))⁻¹)
    {s d : ℕ} {δ : ℝ} (hs : 2*s ≤ d) (hδ : 0 ≤ δ)
    (hδs : δ ≤ ((Fintype.card ι : ℝ)^s)⁻¹)
    (hb : ∀ S : Finset ι, S.Nonempty → S.card ≤ d →
      |∑ x ∈ A, ∏ i ∈ S, ε x i| ≤ δ * (A.card : ℝ)) (z : EuclideanSpace ℂ ι) :
    ∑ x ∈ A, ∑ l, ‖inner ℂ (signColumns ε w x l) z‖^(2*s) ≤
      signMomentConst s * (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)^s *
        A.card * ‖z‖^(2*s) := by
  rw [sum_comm]
  have h := sum_le_sum (s := (univ : Finset ι)) fun l _ ↦
    sign_column_moment A ε w hε hw hs hδ hb l z
  rw [sum_const, nsmul_eq_mul, card_univ] at h
  exact h.trans (scale_moment (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (pow_nonneg (norm_nonneg _) _) hδs)

variable [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

/-- All nonempty parities of at most d distinct signs have bias at most δ
on every affine space of cardinality at least M. -/
def SignBias (ε : G → ι → ℝ) (d : ℕ) (M δ : ℝ) : Prop :=
  ∀ (H : Submodule (ZMod 2) G) (v : G), M ≤ (pts H).card →
    ∀ S : Finset ι, S.Nonempty → S.card ≤ d →
      |∑ x ∈ pts H + {v}, ∏ i ∈ S, ε x i| ≤ δ * (pts H).card

/-- The affine moment test uses only the flatness of the columns. The same
bias hypothesis works for all 2s ≤ d such that δ ≤ T⁻ˢ. -/
theorem sign_moment [Nonempty ι] (ε : G → ι → ℝ) (w : ι → EuclideanSpace ℂ ι)
    (hε : ∀ x i, (ε x i)^2 = 1) (hw : ∀ l i, ‖w l i‖ = (√(Fintype.card ι : ℝ))⁻¹)
    {s d : ℕ} {M δ : ℝ} (hs : 2*s ≤ d) (hδ : 0 ≤ δ)
    (hδs : δ ≤ ((Fintype.card ι : ℝ)^s)⁻¹) (hb : SignBias ε d M δ) :
    Moment (signColumns ε w) (2*s) M
      (signMomentConst s * (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)^s) := by
  intro H v hsize z
  let A : Finset G := pts H + {v}
  have hc : A.card = (pts H).card := card_add_singleton _ _
  have hb' : ∀ S : Finset ι, S.Nonempty → S.card ≤ d →
      |∑ x ∈ A, ∏ i ∈ S, ε x i| ≤ δ * (A.card : ℝ) := by
    rw [hc]
    exact hb H v hsize
  have h := sign_table_moment A ε w hε hw hs hδ hδs hb' z
  rw [hc] at h
  exact h

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.sign_sum_moment
#print axioms ExplicitRIP.Walsh.sign_column_moment
#print axioms ExplicitRIP.Walsh.sign_moment
#print axioms ExplicitRIP.Walsh.signColumns_orthonormal
#print axioms ExplicitRIP.Walsh.signColumns_norm
#print axioms ExplicitRIP.Walsh.signMomentConst_nonneg
