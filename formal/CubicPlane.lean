import CubicPlaneTrace
import Bivariate

/-! # A uniform bound on the radical of the cubic restricted to a plane -/

namespace ExplicitRIP.Cubic
noncomputable section

variable {E : Type} [Field E]

namespace Plane

private lemma flip_terms {α : Type} (u v : α → E) (m : ℕ) :
    lowerTerms v u m ≤ lowerTerms u v m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, h, rfl⟩
  exact Submodule.subset_span ⟨j, i, by omega, mul_comm _ _⟩

variable [Fintype E] [Algebra (ZMod 2) E] [CharP E 2]

/-- Apply the two leading-term relations in an ordered pair of coordinates. -/
lemma chart_bound (H : Submodule E (Fin 3 → E)) (x₀ : Fin 3 → E)
    (ℓ : E →ₗ[ZMod 2] ZMod 2) (hℓ : ℓ ≠ 0)
    (S : Finset (Fin 3 → E)) (hrad : ∀ x ∈ S, ∀ y ∈ H,
      ℓ (cubic (x₀+x+y) + cubic (x₀+x) + cubic (x₀+y) + cubic x₀) = 0)
    (i j k : ℕ) (hi : i ≤ 4) (hij : j < i) (hj : 2 ≤ j) (hk : k ≤ 4)
    (a b p q r : E) (ha : k < i ∨ a = 0) (hb : k < j ∨ b = 0)
    (lift : E → E → Fin 3 → E) (u v : S → E)
    (hmem : ∀ s t, lift s t ∈ H) (hlift : ∀ x : S, lift (u x) (v x) = x.val)
    (hadd : ∀ s t w z, lift s t + lift w z = lift (s+w) (t+z))
    (heval : ∀ s t, cubic (x₀ + lift s t) = eval i j k a b p q r s t) :
    S.card ≤ 2^15 := by
  have hinj : Function.Injective (fun x : S ↦ (u x, v x)) := by
    intro x y hxy
    apply Subtype.ext
    rw [← hlift x, ← hlift y, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2]
  have hz : lift 0 0 = 0 := by
    apply add_left_cancel (a := lift 0 0)
    simp only [hadd, add_zero]
  have hbase : cubic x₀ = eval i j k a b p q r 0 0 := by
    simpa only [hz, add_zero] using heval 0 0
  obtain ⟨c, hc, htr⟩ := character ℓ hℓ
  have hcoord (x : S) (s t : E) : Algebra.trace (ZMod 2) E
      (c * (eval i j k a b p q r (u x+s) (v x+t) + eval i j k a b p q r (u x) (v x) +
        eval i j k a b p q r s t + eval i j k a b p q r 0 0)) = 0 := by
    have hh := hrad x.val x.property (lift s t) (hmem s t)
    rwa [htr, ← hlift x, add_assoc x₀, hadd, heval, heval, heval, hbase] at hh
  have hu := leading_mem i j k (by omega) hi hk a b p q r c ha hc u v (by
    intro x s
    simpa only [add_zero] using hcoord x s 0)
  have hv := leading_mem j i k hj (by omega) hk b a q p r c hb hc v u (by
    intro x s
    simpa only [eval_swap i j k a b p q r, add_zero] using hcoord x 0 s)
  rw [← Fintype.card_coe S]
  refine (bivariate_card u v hinj hu (flip_terms u v _ hv)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Plane

variable [Fintype E] [Algebra (ZMod 2) E] [CharP E 2]

/-- Every subset of the radical on a two-dimensional affine plane has
at most 2^15 elements. The bound is independent of the extension degree. -/
theorem plane_radical (H : Submodule E (Fin 3 → E)) (hH : Module.finrank E H = 2)
    (x₀ : Fin 3 → E) (ℓ : E →ₗ[ZMod 2] ZMod 2) (hℓ : ℓ ≠ 0)
    (S : Finset (Fin 3 → E)) (hs : ∀ x ∈ S, x ∈ H)
    (hrad : ∀ x ∈ S, ∀ y ∈ H,
      ℓ (cubic (x₀+x+y) + cubic (x₀+x) + cubic (x₀+y) + cubic x₀) = 0) :
    S.card ≤ 2^15 := by
  rcases Plane.charts H hH with ⟨a, b, hab⟩ | ⟨a, ha⟩ | hzero
  · refine Plane.chart_bound H x₀ ℓ hℓ S hrad 4 3 2 (by decide) (by decide)
      (by decide) (by decide) a b (x₀ 0) (x₀ 1) (x₀ 2)
      (.inl (by decide)) (.inl (by decide)) (fun s t ↦ ![s, t, a*s+b*t])
      (fun x ↦ x.val 0) (fun x ↦ x.val 1) ?_ ?_ ?_ ?_
    · exact fun s t ↦ (hab _).mpr rfl
    · intro x
      have h := (hab x.val).mp (hs _ x.property)
      funext j
      fin_cases j <;> simp [h]
    · intro s t w z
      funext j
      fin_cases j <;> simp
      ring
    · intro s t
      rfl
  · refine Plane.chart_bound H x₀ ℓ hℓ S hrad 4 2 3 (by decide) (by decide)
      (by decide) (by decide) a 0 (x₀ 0) (x₀ 2) (x₀ 1)
      (.inl (by decide)) (.inr rfl) (fun s t ↦ ![s, a*s, t])
      (fun x ↦ x.val 0) (fun x ↦ x.val 2) ?_ ?_ ?_ ?_
    · exact fun s t ↦ (ha _).mpr rfl
    · intro x
      have h := (ha x.val).mp (hs _ x.property)
      funext j
      fin_cases j <;> simp [h]
    · intro s t w z
      funext j
      fin_cases j <;> simp [mul_add]
    · intro s t
      norm_num [cubic, Plane.eval]
      ac_rfl
  · refine Plane.chart_bound H x₀ ℓ hℓ S hrad 3 2 4 (by decide) (by decide)
      (by decide) (by decide) 0 0 (x₀ 1) (x₀ 2) (x₀ 0)
      (.inr rfl) (.inr rfl) (fun s t ↦ ![0, s, t])
      (fun x ↦ x.val 1) (fun x ↦ x.val 2) ?_ ?_ ?_ ?_
    · exact fun s t ↦ (hzero _).mpr rfl
    · intro x
      have h := (hzero x.val).mp (hs _ x.property)
      funext j
      fin_cases j <;> simp [h]
    · intro s t w z
      funext j
      fin_cases j <;> simp
    · intro s t
      norm_num [cubic, Plane.eval]
      ac_rfl

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.plane_radical
