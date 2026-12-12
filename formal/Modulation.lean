import HotOperator
import Domination

/-!
# Modulated Walsh rectangles

Work with unnormalized bilinear forms first. A hot row is selected by
its physical point, regardless of how many modulation indices occur.
All estimates hold for arbitrary complex unit phases.
-/

open Finset Real
open scoped ComplexConjugate Pointwise

namespace ExplicitRIP.Walsh
noncomputable section

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
variable (Q : G →ₗ[ZMod 2] G →ₗ[ZMod 2] ZMod 2)
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def modEntry (u : G → ι → V) (x y : G × ι) : ℂ :=
  χ Q x.1 y.1 * inner ℂ (u x.1 x.2) (u y.1 y.2)

def paired (u : G → ι → V) (A B : Finset (G × ι)) (c f : G × ι → ℂ) : ℂ :=
  ∑ x ∈ A, c x * ∑ y ∈ B, f y * modEntry Q u x y

lemma paired_symm (u : G → ι → V) (A B : Finset (G × ι)) (c f : G × ι → ℂ) :
    paired Q u A B c f =
      ∑ y ∈ B, f y * ∑ x ∈ A, c x * (χ Q x.1 y.1 * inner ℂ (u x.1 x.2) (u y.1 y.2)) := by
  simp only [paired, modEntry, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

lemma paired_cool (u : G → ι → V) (A B : Finset (G × ι)) (c f : G × ι → ℂ)
    (hc : ∀ x, ‖c x‖ = 1) {t : ℝ}
    (hcold : ∀ x ∈ A, ¬hot Q u B f t x.1) :
    ‖paired Q u A B c f‖ ≤ (A.card : ℝ) * (B.card * t) := by
  unfold paired
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  have h : ‖inner ℂ (u x.1 x.2) (signal Q u B f x.1)‖ < B.card * t :=
    lt_of_not_ge (fun h ↦ hcold x hx ⟨x.2, h⟩)
  rw [norm_mul, hc, one_mul]
  simpa only [modEntry, signal, inner_sum, inner_smul_right, mul_assoc] using h.le

lemma two_piece_bound {u v : ℂ} {a b M S t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (has : a ≤ S) (hbs : b ≤ S)
    (hu : ‖u‖^2 ≤ M * a * b) (hv : ‖v‖ ≤ a * (b * t)) :
    ‖u+v‖^2 ≤ 2 * (M + S^2 * t^2) * a * b := by
  have hab : a * b ≤ S^2 := by rw [sq]; exact mul_le_mul has hbs hb hS
  have hvs : ‖v‖^2 ≤ (S^2 * t^2) * a * b := by
    calc
      _ ≤ (a * (b*t))^2 := pow_le_pow_left₀ (norm_nonneg _) hv _
      _ = a*b*(t^2*a*b) := by ring
      _ ≤ S^2*(t^2*a*b) := mul_le_mul_of_nonneg_right hab (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (‖u‖+‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    _ ≤ 2 * (‖u‖^2 + ‖v‖^2) := by nlinarith only [sq_nonneg (‖u‖-‖v‖)]
    _ ≤ 2 * (M*a*b + S^2*t^2*a*b) :=
      mul_le_mul_of_nonneg_left (add_le_add hu hvs) (by norm_num)
    _ = _ := by ring

variable [Fintype G] [DecidableEq G] [Fintype ι] [Nonempty ι]
variable {p : ℕ} {S M δ K t L R : ℝ}

/-- An abstract version of pointwise domination for flat vectors.
The hypothesis will be discharged by orthonormal synthesis. -/
def Dominated (u : G → ι → V) : Prop :=
  ∀ (A B : Finset (G × ι)) (c f : G × ι → ℂ),
    (∀ x, ‖c x‖ = 1) → (∀ y, ‖f y‖ = 1) →
    ‖paired Q u A B c f‖^2 ≤
      ‖restricted Q (A.image Prod.fst) (B.image Prod.fst)‖^2 *
        (Fintype.card G : ℝ) * A.card * B.card

theorem flat_modulated (hQ : Q.SeparatingLeft) (u : G → ι → V)
    (hu : ∀ x i, ‖u x i‖ = 1) (hd : Dominated Q u)
    (h : Scales p (Fintype.card G) S M δ K t L R)
    (hml : Moment u (p+1) M L) (hmr : Moment u (p+3) M R)
    (A B : Finset (G × ι)) (hB : B.Nonempty)
    (ha : (A.card : ℝ) ≤ S) (hb : (B.card : ℝ) ≤ S)
    (c f : G × ι → ℂ) (hc : ∀ x, ‖c x‖ = 1) (hf : ∀ y, ‖f y‖ = 1) :
    ‖paired Q u A B c f‖^2 ≤
      2 * ((1+log S)*δ*(Fintype.card G : ℝ) + S^2*t^2) * A.card * B.card := by
  classical
  let bad (x : G × ι) := hot Q u B f t x.1
  let D := A.filter bad
  let E := A.filter (fun x ↦ ¬bad x)
  have hdA : (D.card : ℝ) ≤ A.card := Nat.cast_le.mpr (card_filter_le _ _)
  have heA : (E.card : ℝ) ≤ A.card := Nat.cast_le.mpr (card_filter_le _ _)
  have hhot : ∀ x ∈ D.image Prod.fst, hot Q u B f t x := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hr).2
  have hsize : ((D.image Prod.fst).card : ℝ) ≤ S :=
    (Nat.cast_le.mpr card_image_le).trans (hdA.trans ha)
  have hhotop := hot_operator Q hQ u hu h hml hmr B hB hb f
    (fun y _ ↦ (hf y).le) _ hsize hhot
  have heq : paired Q u A B c f = paired Q u D B c f + paired Q u E B c f :=
    (sum_filter_add_sum_filter_not A bad
      (fun x ↦ c x * ∑ y ∈ B, f y * modEntry Q u x y)).symm
  rw [heq]
  apply two_piece_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (zero_le_one.trans h.cap) ha hb
  · apply (hd D B c f hc hf).trans
    have hl := log_nonneg h.cap
    have hδ := h.gain
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hhotop.le (Nat.cast_nonneg _))
      hdA (Nat.cast_nonneg _) (by positivity)
  · have ht := h.cutoff
    exact (paired_cool Q u E B c f hc (fun _ hx ↦ (mem_filter.mp hx).2)).trans
      (mul_le_mul_of_nonneg_right heA (by positivity))

lemma log_cap {α : Type*} {A : Finset α} (ha : (A.card : ℝ) ≤ S) (hs : 1 ≤ S) :
    0 ≤ 1 + log A.card ∧ 1 + log A.card ≤ 1 + log S := by
  by_cases he : A.Nonempty
  · exact ⟨add_nonneg zero_le_one (log_nonneg (by exact_mod_cast he.card_pos)),
      add_le_add_right (log_le_log (Nat.cast_pos.mpr he.card_pos) ha) _⟩
  · simp [not_nonempty_iff_eq_empty.mp he, log_nonneg hs]

variable {κ : Type*} [Fintype κ]

omit [Fintype ι] [Nonempty ι] in
lemma dominates_orthonormal (u : G → ι → EuclideanSpace ℂ κ)
    (hu : ∀ x, Orthonormal ℂ (u x)) : Dominated Q u := by
  intro A B c f hc hf
  rw [paired_symm]
  exact flat_domination Q u hu A B c f hc hf

/-- Operator norm of the actual modulated matrix, normalized by |G|^(1/2).
This proves the local block estimate from the two affine moments and
the scalar comparisons in Scales. There are no restrictions on the
complex coefficients or the multiplicities of the physical points. -/
theorem modulated_norm_sq [DecidableEq ι] (hQ : Q.SeparatingLeft) (u : G → ι → EuclideanSpace ℂ κ)
    (hu : ∀ x, Orthonormal ℂ (u x))
    (h : Scales p (Fintype.card G) S M δ K t L R)
    (hml : Moment u (p+1) M L) (hmr : Moment u (p+3) M R)
    (A B : Finset (G × ι)) (ha : (A.card : ℝ) ≤ S) (hb : (B.card : ℝ) ≤ S) :
    ‖modulatedRestricted Q u A B‖^2 ≤
      (1+log S)^2 * (2 * ((1+log S)*δ + S^2*t^2/(Fintype.card G : ℝ))) := by
  classical
  let N : ℝ := Fintype.card G
  let C := 2 * ((1+log S)*δ*N + S^2*t^2)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl := log_nonneg h.cap
  have hδ := h.gain
  have hC : 0 ≤ C := by unfold C; positivity
  have hraw :
      ‖(Matrix.toEuclideanLin (Matrix.of fun (r : B) (x : A) ↦
        modEntry Q u x.val r.val)).toContinuousLinearMap‖^2 ≤
      (1+log S)^2 * C := by
    apply le_trans (b := (1 + log A.card)*((1 + log B.card)*C))
    · apply opNorm_of_flat (modEntry Q u) A B C hC
      intro A' hA' _ B' hB' hne c f hc hf
      have hh := flat_modulated Q hQ u (fun x i ↦ (hu x).norm_eq_one i)
        (dominates_orthonormal Q u hu) h hml hmr A' B' hne
        ((Nat.cast_le.mpr (card_le_card hA')).trans ha)
        ((Nat.cast_le.mpr (card_le_card hB')).trans hb) c f hc hf
      rw [paired_symm] at hh
      exact hh
    · rw [← mul_assoc, sq]
      obtain ⟨ha₀, ha₁⟩ := log_cap ha h.cap
      obtain ⟨hb₀, hb₁⟩ := log_cap hb h.cap
      exact mul_le_mul_of_nonneg_right (mul_le_mul ha₁ hb₁ hb₀ (ha₀.trans ha₁)) hC
  rw [modulatedRestricted, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), mul_pow, inv_pow, sq_sqrt (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hraw (inv_nonneg.mpr hn.le)).trans_eq
  change N⁻¹ * ((1 + log S)^2 * C) =
    (1+log S)^2 * (2*((1+log S)*δ + S^2*t^2/N))
  unfold C
  field_simp

end
end ExplicitRIP.Walsh

#print axioms ExplicitRIP.Walsh.modulated_norm_sq

#print axioms ExplicitRIP.Walsh.flat_modulated
