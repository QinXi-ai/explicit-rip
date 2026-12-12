import RestrictedSampling

/-! # The second list and the actual degree weights -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.Slope

variable {Ω R Y A I : Type} [Fintype Ω] [Fintype R] [DecidableEq Y] [Fintype A] [Fintype I]

/-- The degree used to dominate a column of the mask. Repeated passes
for different first seeds are counted just once for each second seed. -/
def degree (Z : R → Ω → Y) (ψ : Ω → A) (D : I → A → Finset Y) (x : Ω) : ℕ :=
  (univ.filter fun r ↦ ∃ i, Z r x ∈ D i (ψ x)).card

omit [Fintype Ω] [Fintype A] in
lemma degree_mono (Z : R → Ω → Y) (ψ : Ω → A) (D : I → A → Finset Y)
    (x : Ω) (S : Finset R) (hs : ∀ r ∈ S, ∃ i, Z r x ∈ D i (ψ x)) :
    S.card ≤ degree Z ψ D x :=
  card_le_card (fun r hr ↦ mem_filter.mpr ⟨mem_univ r, hs r hr⟩)

theorem degree_weight [Nonempty R] {Z : R → Ω → Y} {u M c : ℝ} {n : ℕ}
    (h : SecondHits Z u M c n) (ha : Fintype.card A ≤ n)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x ≤ u * ∑ z, w z)
    (ψ : Ω → A) (D : I → A → Finset Y) {B : ℝ}
    (hD : ∀ i a, ((D i a).card:ℝ) ≤ B) (hB : Fintype.card I * B ≤ M) :
    ∑ x, (degree Z ψ D x : ℝ) * w x ≤ c * Fintype.card R * ∑ z, w z := by
  let L (a) := univ.biUnion (fun i ↦ D i a)
  have hL (a) : ((L a).card:ℝ) ≤ M := by
    have hc : (L a).card ≤ ∑ i, (D i a).card := card_biUnion_le
    refine (Nat.cast_le (α:=ℝ) |>.mpr hc).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (s:=univ) (fun i _ ↦ hD i a)).trans ?_
    rwa [sum_const, card_univ, nsmul_eq_mul]
  have hh := weighted_hits (fun r x ↦ Z r x ∈ L (ψ x)) (u:=u) (c:=c)
    (fun μ hn hp hm ↦ h μ hn hp hm A ha ψ (fun _ ↦ L) (fun _ ↦ hL)) w hw hu
  refine le_trans (le_of_eq ?_) hh
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [L, mem_biUnion, mem_univ, true_and, ← sum_filter, sum_const,
    nsmul_eq_mul, degree]

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem degree_line [Nonempty R] {Z : R → V K m → Y} {u M c : ℝ} {n : ℕ}
    (h : SecondHits Z u M c n) (ht : t ≠ 0) (ha : Fintype.card A ≤ n)
    (ψ : V K m → A) (D : I → A → Finset Y) {B : ℝ}
    (hD : ∀ i a, ((D i a).card:ℝ) ≤ B) (hB : Fintype.card I * B ≤ M)
    (y : V K m) (f : V K m → E)
    (S : Finset (V K m)) (hf : ∀ w, w ∉ S → f w = 0)
    (hS : (S.card:ℝ) ≤ u * Fintype.card (V K m)) :
    ∑ X, (degree Z ψ D X : ℝ) * ‖lineFourier t y f X‖^2 ≤
      c * Fintype.card R * en f := by
  have hc : (0:ℝ) < Fintype.card (V K m) := by positivity
  have hu (X : V K m) : ‖lineFourier t y f X‖^2 ≤ u * ∑ z, ‖lineFourier t y f z‖^2 := by
    rw [lineFourier_parseval ht]
    exact (line_max_energy t y X f S hf).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hc).mpr hS) (en_nonneg f))
  simpa only [lineFourier_parseval ht, en] using degree_weight h ha
    (fun X ↦ ‖lineFourier t y f X‖^2) (fun _ ↦ sq_nonneg _) hu ψ D hD hB

/-- Weighted degree estimate for all lines on one plane, after the
ordinary input is restricted to candidate lines of this direction. -/
theorem degree_en [Nonempty R] {Z : R → V K m → Y} {u M c : ℝ} {n : ℕ}
    (h : SecondHits Z u M c n) (ht : t ≠ 0) (ha : Fintype.card A ≤ n)
    (ψ : V K m → A) (D : V K m → I → A → Finset Y) {B : ℝ}
    (hD : ∀ p i a, ((D p i a).card:ℝ) ≤ B) (hB : Fintype.card I * B ≤ M)
    (y : V K m) (f : Plane K m → E)
    (S : V K m → Finset (V K m)) (hf : ∀ p w, w ∉ S p → lineSlice t p f w = 0)
    (hS : ∀ p, ((S p).card:ℝ) ≤ u * Fintype.card (V K m)) :
    ∑ p, ∑ X, (degree Z ψ (D p) X : ℝ) * ‖lineFourier t y (lineSlice t p f) X‖^2 ≤
      c * Fintype.card R * en f := by
  rw [← slices_en t f, mul_sum]
  exact sum_le_sum fun p _ ↦ degree_line h ht ha ψ (D p) (hD p) hB y _ (S p) (hf p) (hS p)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.degree_mono
#print axioms ExplicitRIP.Geometry.degree_weight
#print axioms ExplicitRIP.Geometry.degree_en
