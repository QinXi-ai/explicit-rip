import WalshEnergy

/-!
# Affine moments and annihilator averaging

The constants L and R below are per-point moment bounds. No independence
assumption is made. The two sides may use different bases at each point.
For exponent p+3 on the right we use p+1 on the left.
-/

open Finset Real
open scoped ComplexConjugate Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

/-- Discrete Hölder with an integer exponent. -/
theorem power_sum_le {ι : Type*} (A : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ A, 0 ≤ f i) (p : ℕ) :
    (∑ i ∈ A, f i)^(p+1) ≤ (A.card : ℝ)^p * ∑ i ∈ A, (f i)^(p+1) := by
  by_cases hA : A.Nonempty
  · have hn : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hsum : ∑ _i ∈ A, (A.card : ℝ)⁻¹ = 1 := by
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
    have h := (convexOn_pow (𝕜 := ℝ) (p+1)).map_sum_le
      (w := fun _ => (A.card : ℝ)⁻¹) (p := f) (fun _ _ ↦ (inv_pos.mpr hn).le)
      hsum (fun i hi ↦ hf i hi)
    simp only [smul_eq_mul, ← mul_sum, mul_pow, inv_pow, inv_mul_le_iff₀
      (pow_pos hn (p+1))] at h
    simpa only [pow_succ (A.card : ℝ), mul_assoc, mul_inv_cancel_left₀ hn.ne'] using h
  · simp [not_nonempty_iff_eq_empty.mp hA]

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
variable (Q : G →ₗ[ZMod 2] G →ₗ[ZMod 2] ZMod 2)

/-- Right annihilator for a possibly nonsymmetric pairing. -/
def rightAnn (H : Submodule (ZMod 2) G) : Submodule (ZMod 2) G where
  carrier := {w | ∀ x ∈ H, Q x w = 0}
  add_mem' := by
    intro a b ha hb x hx
    rw [map_add, ha x hx, hb x hx, add_zero]
  zero_mem' := fun x _ ↦ map_zero _
  smul_mem' := by
    intro r w hw x hx
    rw [map_smul, hw x hx, smul_zero]

variable [Fintype G]

def pts (H : Submodule (ZMod 2) G) := (H : Set G).toFinite.toFinset

@[simp] lemma mem_pts {H : Submodule (ZMod 2) G} {x : G} :
    x ∈ pts H ↔ x ∈ H := Set.Finite.mem_toFinset _

lemma pts_pos (H : Submodule (ZMod 2) G) : 0 < ((pts H).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0, mem_pts.mpr H.zero_mem⟩)

lemma ann_sum (H : Submodule (ZMod 2) G) (w : G) [Decidable (w ∈ rightAnn Q H)] :
    ∑ x ∈ pts H, χ Q x w = if w ∈ rightAnn Q H then ((pts H).card : ℂ) else 0 := by
  by_cases hw : w ∈ rightAnn Q H
  · rw [ite_eq_left hw, sum_congr rfl (g := fun _ ↦ (1 : ℂ)) (fun x hx ↦
      show χ Q x w = 1 from ite_eq_left (hw x (mem_pts.mp hx)))]
    simp
  rw [ite_eq_right hw]
  change ¬ ∀ x ∈ H, Q x w = 0 at hw
  push Not at hw
  obtain ⟨a, ha, hneg⟩ := hw
  have hshift : (∑ x ∈ pts H, χ Q (x+a) w) = ∑ x ∈ pts H, χ Q x w := by
    apply sum_bijective (Equiv.addRight a) (Equiv.addRight a).bijective
    · intro x
      simp only [mem_pts, Equiv.coe_addRight]
      exact (H.add_mem_iff_left ha).symm
    · exact fun _ _ ↦ rfl
  have hχ : χ Q a w = -1 := ite_eq_right hneg
  simp only [χ_add_left, hχ, mul_neg_one, sum_neg_distrib] at hshift
  exact (mul_eq_zero.mp (show (2 : ℂ) * ∑ x ∈ pts H, χ Q x w = 0 from by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hshift.symm)).resolve_left (by norm_num)

theorem ann_card (hQ : Q.SeparatingLeft) (H : Submodule (ZMod 2) G) :
    ((pts H).card : ℝ) * (pts (rightAnn Q H)).card = Fintype.card G := by
  classical
  have hs : (∑ x ∈ pts H, ∑ w, χ Q x w) = (Fintype.card G : ℂ) := by
    rw [sum_eq_single_of_mem 0 (mem_pts.mpr H.zero_mem) (fun x _ hx ↦ sum_χ_zero Q hQ hx)]
    simp [χ]
  rw [sum_comm] at hs
  simp only [ann_sum, ← sum_filter, sum_const, nsmul_eq_mul] at hs
  have he : univ.filter (fun w ↦ w ∈ rightAnn Q H) = pts (rightAnn Q H) := by
    ext
    simp
  rw [he, mul_comm] at hs
  exact_mod_cast hs

variable [DecidableEq G]

lemma translate_sum (H : Submodule (ZMod 2) G) (v : G) (f : G → ℝ) :
    ∑ w ∈ pts H, f (v+w) = ∑ x ∈ pts H + {v}, f x := by
  refine sum_bij (fun w _ ↦ v+w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ add_left_cancel h)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · exact mem_add.mpr ⟨w, hw, v, mem_singleton_self _, add_comm w v⟩
  · obtain ⟨w, hw, v', hv', h⟩ := mem_add.mp hx
    rw [mem_singleton.mp hv'] at h
    exact ⟨w, hw, (add_comm v w).trans h⟩

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A p-th absolute moment test on all translates of subspaces of size
at least M. Here C is a per-point bound, summed over all labels. -/
def Moment (u : G → ι → V) (p : ℕ) (M C : ℝ) : Prop :=
  ∀ (H : Submodule (ZMod 2) G) (v : G), M ≤ (pts H).card → ∀ z : V,
    ∑ x ∈ pts H + {v}, ∑ i, ‖inner ℂ (u x i) z‖^p ≤ C * (pts H).card * ‖z‖^p

omit [DecidableEq G] [Fintype G] in
/-- A vector Fourier sum, with one summand per physical point. -/
def packet (P : Finset G) (g : G → V) (y : G) : V :=
  ∑ x ∈ P, χ Q x y • g x

lemma packet_shift (P : Finset G) (g : G → V) (y w : G)
    (H : Submodule (ZMod 2) G) (v : G) (hP : P ⊆ pts H + {v})
    (hw : w ∈ pts (rightAnn Q H)) :
    packet Q P g (y+w) = χ Q v w • packet Q P g y := by
  rw [packet, packet, smul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨a, ha, b, hb, h⟩ := mem_add.mp (hP hx)
  rw [mem_singleton.mp hb] at h
  have ht : χ Q x w = χ Q v w := by
    have ha' : Q a w = 0 := (mem_pts.mp hw) a (mem_pts.mp ha)
    rw [← h, χ_add_left, show χ Q a w = 1 from ite_eq_left ha', one_mul]
  rw [χ_add_right, ht, mul_comm, mul_smul]

/-- The right test is applied to a constant vector by translating the
full nonnegative sum, exploiting covariance on the annihilator. -/
theorem average_moment (P : Finset G) (g : G → V) (u : G → ι → V)
    (H : Submodule (ZMod 2) G) (v : G) (hP : P ⊆ pts H + {v})
    {p : ℕ} {M C : ℝ} (hm : Moment u p M C)
    (hsize : M ≤ (pts (rightAnn Q H)).card) :
    ∑ y, ∑ j, ‖inner ℂ (u y j) (packet Q P g y)‖^p ≤
      C * ∑ y, ‖packet Q P g y‖^p := by
  let A := rightAnn Q H
  let f (y : G) (z : V) := ∑ j, ‖inner ℂ (u y j) z‖^p
  let z := packet Q P g
  have ht (w : G) (hw : w ∈ pts A) :
      ∑ y, f (y+w) (z y) = ∑ y, f y (z y) := by
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun y ↦ ?_
    change f (y+w) (packet Q P g y) = f (y+w) (packet Q P g (y+w))
    rw [packet_shift Q P g y w H v hP hw]
    simp only [f, inner_smul_right, norm_mul, norm_χ, one_mul]
  apply le_of_mul_le_mul_left _ (pts_pos A)
  change ((pts A).card : ℝ) * (∑ y, f y (z y)) ≤ _ * (C * ∑ y, ‖z y‖^p)
  calc
    _ = ∑ w ∈ pts A, ∑ y, f (y+w) (z y) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun w hw ↦ (ht w hw).symm
    _ = ∑ y, ∑ w ∈ pts A, f (y+w) (z y) := sum_comm
    _ ≤ ∑ y, C * (pts A).card * ‖z y‖^p := by
      refine sum_le_sum fun y _ ↦ ?_
      rw [translate_sum A y (fun x ↦ f x (z y))]
      exact hm A y hsize (z y)
    _ = _ := by rw [← mul_sum, mul_comm C, mul_assoc]

/-- The other moment controls a packet with an arbitrary choice of one
modulation label and an arbitrary phase at every selected point. -/
theorem packet_bound (P : Finset G) (u : G → ι → V)
    (l : G → ι) (c : G → ℂ) (hc : ∀ x ∈ P, ‖c x‖ = 1)
    (H : Submodule (ZMod 2) G) (v : G) (hP : P ⊆ pts H + {v})
    {p : ℕ} {M C : ℝ} (hm : Moment u (p+1) M C)
    (hC : 0 ≤ C) (hsize : M ≤ (pts H).card) (y : G) :
    ‖packet Q P (fun x ↦ c x • u x (l x)) y‖^(p+1) ≤
      (P.card : ℝ)^p * (C * (pts H).card) := by
  let z := packet Q P (fun x ↦ c x • u x (l x)) y
  let a (x : G) := ‖inner ℂ (u x (l x)) z‖
  have ha (x : G) : 0 ≤ a x := norm_nonneg _
  have hs : ‖z‖ ^ 2 ≤ ∑ x ∈ P, a x := by
    have hn : ‖inner ℂ z z‖ = ‖z‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [← hn]
    have he : inner ℂ z z = ∑ x ∈ P, inner ℂ (χ Q x y • c x • u x (l x)) z :=
      sum_inner P (fun x ↦ χ Q x y • c x • u x (l x)) z
    rw [he]
    apply (norm_sum_le _ _).trans_eq
    refine sum_congr rfl fun x hx ↦ ?_
    simp only [inner_smul_left, norm_mul, Complex.norm_conj, norm_χ, hc x hx, one_mul, a]
  have ht : ∑ x ∈ P, (a x)^(p+1) ≤ C * (pts H).card * ‖z‖^(p+1) := by
    apply le_trans _ (hm H v hsize z)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hP
      (fun x _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
    refine sum_le_sum fun x _ ↦ ?_
    exact single_le_sum (f := fun i ↦ ‖inner ℂ (u x i) z‖^(p+1))
      (fun i _ ↦ by positivity) (mem_univ (l x))
  by_cases hz : z = 0
  · change ‖z‖^(p+1) ≤ _
    simp only [hz, norm_zero, zero_pow (Nat.succ_ne_zero _)]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hz) (p+1))
  change ‖z‖^(p+1) * ‖z‖^(p+1) ≤ _
  rw [← mul_pow, ← sq]
  apply (pow_le_pow_left₀ (sq_nonneg _) hs _).trans
  apply (power_sum_le P a (fun i _ ↦ ha i) p).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

omit [DecidableEq G] [Fintype G] [Fintype ι] in
/-- Right coefficients lifted pointwise and transformed without normalization. -/
def signal (u : G → ι → V) (B : Finset (G × ι)) (f : G × ι → ℂ) (x : G) : V :=
  ∑ r ∈ B, (f r * χ Q x r.1) • u r.1 r.2

omit [DecidableEq G] [Fintype G] [Fintype ι] in
/-- One exceptional modulation index per physical point is enough. -/
def hot (u : G → ι → V) (B : Finset (G × ι)) (f : G × ι → ℂ) (t : ℝ) (x : G) : Prop :=
  ∃ i, B.card * t ≤ ‖inner ℂ (u x i) (signal Q u B f x)‖

omit [DecidableEq G] [Fintype G] [Fintype ι] in
lemma pair_signal (P : Finset G) (g : G → V) (u : G → ι → V)
    (B : Finset (G × ι)) (f : G × ι → ℂ) :
    ∑ x ∈ P, inner ℂ (g x) (signal Q u B f x) =
    ∑ r ∈ B, f r * inner ℂ (packet Q P g r.1) (u r.1 r.2) := by
  simp only [signal, packet, inner_sum, sum_inner, inner_smul_left, conj_χ,
    inner_smul_right, mul_sum, mul_assoc]
  exact sum_comm

omit [DecidableEq G] [Fintype G] [Fintype ι] in
lemma hot_phases [Nonempty ι] (P : Finset G) (u : G → ι → V)
    (B : Finset (G × ι)) (f : G × ι → ℂ) (t : ℝ)
    (hh : ∀ x ∈ P, hot Q u B f t x) :
    ∃ (l : G → ι) (c : G → ℂ), (∀ x, ‖c x‖ = 1) ∧
      P.card * B.card * t ≤
        ‖∑ x ∈ P, inner ℂ (c x • u x (l x)) (signal Q u B f x)‖ := by
  classical
  have h : ∀ x : G, ∃ i, x ∈ P →
      B.card * t ≤ ‖inner ℂ (u x i) (signal Q u B f x)‖ := by
    intro x
    by_cases hx : x ∈ P
    · obtain ⟨i, hi⟩ := hh x hx
      exact ⟨i, fun _ ↦ hi⟩
    · exact ⟨Classical.arbitrary ι, fun h ↦ (hx h).elim⟩
  choose l hl using h
  let a (x : G) := inner ℂ (u x (l x)) (signal Q u B f x)
  refine ⟨l, fun x ↦ conj (phase (a x)), fun x ↦ by simp, ?_⟩
  have he (x : G) : inner ℂ (conj (phase (a x)) • u x (l x)) (signal Q u B f x) =
      (‖a x‖ : ℂ) := by
    rw [inner_smul_left, starRingEnd_self_apply]
    exact phase_mul (a x)
  simp only [he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
  have hs := sum_le_sum (s := P) (f := fun _ ↦ (B.card : ℝ) * t)
    (g := fun x ↦ ‖a x‖) hl
  simpa only [sum_const, nsmul_eq_mul, mul_assoc] using hs

omit [DecidableEq G] [Module (ZMod 2) G] [AddCommGroup G] in
lemma power_pair_bound (B : Finset (G × ι)) (u : G → ι → V)
    (f : G × ι → ℂ) (hf : ∀ r ∈ B, ‖f r‖ ≤ 1) (z : G → V) (p : ℕ) :
    ‖∑ r ∈ B, f r * inner ℂ (z r.1) (u r.1 r.2)‖^(p+1) ≤
      (B.card : ℝ)^p * ∑ y, ∑ j, ‖inner ℂ (u y j) (z y)‖^(p+1) := by
  let a (r : G × ι) := ‖inner ℂ (u r.1 r.2) (z r.1)‖
  have ha (r : G × ι) : 0 ≤ a r := norm_nonneg _
  have hs : ‖∑ r ∈ B, f r * inner ℂ (z r.1) (u r.1 r.2)‖ ≤ ∑ r ∈ B, a r := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun r hr ↦ ?_
    rw [norm_mul, norm_inner_symm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf r hr)
  apply (pow_le_pow_left₀ (norm_nonneg _) hs _).trans
  apply (power_sum_le B a (fun r _ ↦ ha r) p).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := sum_le_univ_sum_of_nonneg (s := B) (f := fun r ↦ a r ^ (p+1))
    (fun r ↦ pow_nonneg (ha r) _)
  rw [Fintype.sum_prod_type] at h
  exact h

/-- Cancel the common factors in the two applications of Hölder. -/
lemma cancel_dual {m b t N h L R : ℝ} {p : ℕ} (hm : 0 < m) (hb : 0 < b)
    (hupper : (m * b * t)^(p+3) ≤
      b^(p+2) * (R * ((m^p * (L*h)) * (N*m)))) :
    b * m^2 * t^(p+3) ≤ L * R * N * h := by
  apply le_of_mul_le_mul_left _ (show 0 < m^(p+1) * b^(p+2) by positivity)
  calc
    _ = (m*b*t)^(p+3) := by simp only [mul_pow, pow_add]; ring
    _ ≤ _ := hupper
    _ = _ := by simp only [pow_add]; ring

/-- Dual upper bound on the squared overlap of hot physical points with
one affine slice on which both the primal and dual moment tests apply.
There may be any number of modulation indices on the right at a point. -/
theorem hot_affine [Nonempty ι] (hQ : Q.SeparatingLeft)
    (u : G → ι → V) (hu : ∀ x i, ‖u x i‖ = 1)
    (B : Finset (G × ι)) (hB : B.Nonempty) (f : G × ι → ℂ)
    (hf : ∀ r ∈ B, ‖f r‖ ≤ 1) {p : ℕ} {t M L R : ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hml : Moment u (p+1) M L) (hmr : Moment u (p+3) M R)
    (H : Submodule (ZMod 2) G) (v : G)
    (hsize : M ≤ (pts H).card) (hdual : M ≤ (pts (rightAnn Q H)).card)
    (P : Finset G) (hne : P.Nonempty) (hP : P ⊆ pts H + {v})
    (hh : ∀ x ∈ P, hot Q u B f t x) :
    (B.card : ℝ) * (P.card : ℝ)^2 * t^(p+3) ≤
      L * R * (Fintype.card G : ℝ) * (pts H).card := by
  obtain ⟨l, c, hc, hlow⟩ := hot_phases Q P u B f t hh
  let g : G → V := fun x ↦ c x • u x (l x)
  let z := packet Q P g
  have hg : ∀ x ∈ P, ‖g x‖ = 1 := by
    intro x _
    simp [g, norm_smul, hu, hc]
  have heq : ∑ y, ‖z y‖^2 = (Fintype.card G : ℝ) * P.card :=
    vector_parseval_of_unit Q hQ P g hg
  have hp : ∑ y, ‖z y‖^(p+3) ≤
      ((P.card : ℝ)^p * (L * (pts H).card)) * ((Fintype.card G : ℝ) * P.card) := by
    rw [← heq, mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    have hmax := packet_bound Q P u l c (fun x _ ↦ hc x) H v hP hml hL hsize y
    rw [show p+3 = p+1+2 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
  apply cancel_dual (Nat.cast_pos.mpr hne.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  rw [pair_signal Q P g u B f] at hlow
  apply (pow_le_pow_left₀ (by positivity) hlow _).trans
  apply (power_pair_bound B u f hf z (p+2)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (average_moment Q P g u H v hP hmr hdual).trans
    (mul_le_mul_of_nonneg_left hp hR)

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.hot_affine

#print axioms ExplicitRIP.Walsh.hot_phases
#print axioms ExplicitRIP.Walsh.power_pair_bound

#print axioms ExplicitRIP.Walsh.packet_bound
#print axioms ExplicitRIP.Walsh.average_moment

#print axioms ExplicitRIP.Walsh.ann_card
