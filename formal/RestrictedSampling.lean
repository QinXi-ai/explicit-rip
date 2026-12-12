import RestrictedSplitting
import SlopeOutputBase

/-! # A sampler tested against line energy, with no division by zero -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.Slope

variable {Ω R Y : Type} [Fintype Ω] [Fintype R] [DecidableEq Y]

/-- Homogenize a probability estimate. The zero signal always costs zero. -/
theorem weighted_hits [Nonempty R] (A : R → Ω → Prop) [∀ r, DecidablePred (A r)]
    {u c : ℝ} (h : ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 →
      (∀ x, μ x ≤ u) → (∑ r, ∑ x with A r x, μ x) / (Fintype.card R:ℝ) ≤ c)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, w x ≤ u * ∑ z, w z) :
    (∑ r, ∑ x with A r x, w x) ≤ c * Fintype.card R * ∑ z, w z := by
  have hr : (0:ℝ) < Fintype.card R := by positivity
  rcases (sum_nonneg (s:=univ) (fun x _ ↦ hw x)).eq_or_lt with hz|hz
  · have hzero (x) : w x = 0 := le_antisymm
      ((hu x).trans_eq (by rw [← hz, mul_zero])) (hw x)
    simp [hzero]
  have hs := h (fun x ↦ w x / ∑ z, w z)
    (fun x ↦ div_nonneg (hw x) hz.le) (by rw [← sum_div, div_self hz.ne'])
    (fun x ↦ (div_le_iff₀ hz).mpr (hu x))
  simp only [← sum_div] at hs
  exact (div_le_iff₀ hz).mp ((div_le_iff₀ hr).mp hs)

def FirstHits (Z : R → Ω → Y) (u M c : ℝ) : Prop :=
  ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 → (∀ x, μ x ≤ u) →
    ∀ D : R → Finset Y, (∀ r, ((D r).card:ℝ) ≤ M) →
      (∑ r, ∑ x with Z r x ∈ D r, μ x) / (Fintype.card R:ℝ) ≤ c

def SecondHits (Z : R → Ω → Y) (u M c : ℝ) (n : ℕ) : Prop :=
  ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 → (∀ x, μ x ≤ u) →
    ∀ (A : Type) [Fintype A], Fintype.card A ≤ n → ∀ (ψ : Ω → A)
      (D : R → A → Finset Y), (∀ r a, ((D r a).card:ℝ) ≤ M) →
      (∑ r, ∑ x with Z r x ∈ D r (ψ x), μ x) / (Fintype.card R:ℝ) ≤ c

variable {K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K]
variable {m : ℕ} {t : K}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def selected {U : Submodule K (V K m)} (i : Freq U ≃ Ω)
    (Z : Ω → Y) (D : Finset Y) : Finset (Freq U) :=
  (univ.filter fun a ↦ Z a ∈ D).map i.symm.toEmbedding

omit [Algebra (ZMod 2) K] [Fintype K] [DecidableEq K] in
@[simp] theorem mem_selected {U : Submodule K (V K m)} (i : Freq U ≃ Ω)
    (Z : Ω → Y) (D : Finset Y) (r : Freq U) :
    r ∈ selected i Z D ↔ Z (i r) ∈ D := by simp [selected]

theorem first_line [Nonempty R] {Z : R → Ω → Y} {u M c : ℝ}
    (h : FirstHits Z u M c) (ht : t ≠ 0) {U : Submodule K (V K m)} (i : Freq U ≃ Ω)
    (y : V K m) (f : V K m → E) (D : R → Finset Y) (hD : ∀ r, ((D r).card:ℝ) ≤ M)
    (S : V K m → Finset U) (hf : ∀ w (v : U), v ∉ S w → f (w+v) = 0)
    (hS : ∀ w, ((S w).card:ℝ) ≤ u * Fintype.card U) :
    (∑ r, ∑ X with resFreq U X ∈ selected i (Z r) (D r), ‖lineFourier t y f X‖^2) ≤
      c * Fintype.card R * en f := by
  let a (X : V K m) := ‖lineFourier t y f X‖^2
  let ψ (X : V K m) := i (resFreq U X)
  let w := fiberMass a ψ
  have hw (z) : 0 ≤ w z := fiber_nonneg (fun _ ↦ sq_nonneg _) ψ z
  have he : ∑ z, w z = ∑ X, a X := sum_fiber a ψ
  have hu (z) : w z ≤ u * ∑ z', w z' := by
    have hc : (Fintype.card U:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hr := restricted_energy ht U y (i.symm z) f S hf hS
    rw [mul_div_cancel_right₀ _ hc] at hr
    rw [he]
    unfold w fiberMass ψ a
    simp only [← Equiv.eq_symm_apply]
    exact hr
  have hj := weighted_hits (fun r a ↦ Z r a ∈ D r) (u:=u) (c:=c)
    (fun μ hn hp hm ↦ h μ hn hp hm D hD) w hw hu
  rw [he, show ∑ X, a X = en f from lineFourier_parseval ht y f] at hj
  refine le_trans (le_of_eq ?_) hj
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [mem_selected]
  exact weighted_fiber a ψ (fun z ↦ Z r z ∈ D r)

theorem first_en [Nonempty R] {Z : R → Ω → Y} {u M c : ℝ}
    (h : FirstHits Z u M c) (ht : t ≠ 0) {U : Submodule K (V K m)} (i : Freq U ≃ Ω)
    (y : V K m) (f : Plane K m → E) (D : V K m → R → Finset Y)
    (hD : ∀ p r, ((D p r).card:ℝ) ≤ M)
    (S : V K m → V K m → Finset U)
    (hf : ∀ p w (v : U), v ∉ S p w → lineSlice t p f (w+v) = 0)
    (hS : ∀ p w, ((S p w).card:ℝ) ≤ u * Fintype.card U) :
    (∑ r, en (testProj U t y (fun p ↦ selected i (Z r) (D p r)) f)) ≤
      c * Fintype.card R * en f := by
  simp only [testProj_en ht]
  rw [sum_comm, ← slices_en t f, mul_sum]
  exact sum_le_sum fun p _ ↦ first_line h ht i y _ _ (hD p) (S p) (hf p) (hS p)

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.weighted_hits
#print axioms ExplicitRIP.Geometry.first_line
#print axioms ExplicitRIP.Geometry.first_en
