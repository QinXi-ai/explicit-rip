import BivariateBase
import CubicPlaneGraph

/-! # The radical equations after clearing inverse Frobenius powers

The powers of the test variable can all be brought to 16 inside the trace.
Nondegeneracy then gives ordinary equations on the two coordinates. We
record each lower-degree remainder as membership in a span of monomials.
-/

namespace ExplicitRIP.Cubic.Plane
noncomputable section

variable {E α : Type} [Field E]

section Trace
variable [Fintype E] [Algebra (ZMod 2) E]

lemma character (ℓ : E →ₗ[ZMod 2] ZMod 2) (hℓ : ℓ ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ ∀ z : E, ℓ z = Algebra.trace (ZMod 2) E (c*z) := by
  let L := (Algebra.traceForm (ZMod 2) E).toDual (traceForm_nondegenerate (ZMod 2) E)
  obtain ⟨c, hc⟩ := L.surjective ℓ
  refine ⟨c, fun h ↦ hℓ (hc.symm.trans (by rw [h, map_zero])), fun z ↦ ?_⟩
  rw [← hc]
  exact Algebra.traceForm_apply _ _ _

private lemma tr_power (x : E) (n : ℕ) :
    Algebra.trace (ZMod 2) E (x^(2^n)) = Algebra.trace (ZMod 2) E x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) E ^ n) x
  rwa [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card] at h

private lemma shift (A s : E) (i : ℕ) (hi : i ≤ 4) :
    Algebra.trace (ZMod 2) E (A*s^(2^i)) =
      Algebra.trace (ZMod 2) E (A^(2^(4-i))*s^16) := by
  rw [← tr_power (A*s^(2^i)) (4-i), mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hi]
  rfl

/-- Transfer the Frobenius powers from the test variable to the coefficients. -/
private lemma coefficients [CharP E 2] (i k : ℕ) (hi : i ≤ 4) (hk : k ≤ 4)
    (D A B C F G J : E) (h : ∀ s : E, Algebra.trace (ZMod 2) E
      (D*s + (A*s^2 + B*s + C*s + F*s^(2^i) + G*s + J*s^(2^k))) = 0) :
    D^16 = A^8 + B^16 + C^16 + F^(2^(4-i)) + G^16 + J^(2^(4-k)) := by
  apply CharTwo.add_eq_zero.mp
  apply (traceForm_nondegenerate (ZMod 2) E).1
  intro y
  obtain ⟨s, hs⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) E ^ 4).surjective y
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at hs
  change s^16 = y at hs
  have sh0 (A : E) : Algebra.trace (ZMod 2) E (A*s) =
      Algebra.trace (ZMod 2) E (A^16*s^16) := by
    simpa using shift A s 0 (by decide)
  have sh1 (A : E) : Algebra.trace (ZMod 2) E (A*s^2) =
      Algebra.trace (ZMod 2) E (A^8*s^16) := shift A s 1 (by decide)
  have hh := h s
  simp only [map_add, sh0, sh1, shift _ s i hi, shift _ s k hk] at hh
  rw [← hs, Algebra.traceForm_apply]
  simpa only [add_mul, map_add] using hh
end Trace

private lemma left_monomial (u v : α → E) {d m : ℕ} (h : d < m) :
    u^d ∈ lowerTerms u v m :=
  Submodule.subset_span (s := {f | ∃ i j : ℕ, i+j < m ∧ f = u^i * v^j})
    ⟨d, 0, h, by simp⟩

private lemma right_monomial (u v : α → E) {d m : ℕ} (h : d < m) :
    v^d ∈ lowerTerms u v m :=
  Submodule.subset_span (s := {f | ∃ i j : ℕ, i+j < m ∧ f = u^i * v^j})
    ⟨0, d, by simpa, by simp⟩

variable [CharP E 2]

private lemma mix_power (u v : α → E) (a b : E) {d m : ℕ} (h : 2^d < m) :
    (a • u + b • v)^(2^d) ∈ lowerTerms u v m := by
  have he : (a • u + b • v)^(2^d) = a^(2^d) • u^(2^d) + b^(2^d) • v^(2^d) := by
    funext x
    simp only [Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_pow_char_pow _ _ 2 d, mul_pow]
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (left_monomial u v h))
    (Submodule.smul_mem _ _ (right_monomial u v h))

variable [Fintype E] [Algebra (ZMod 2) E]

private lemma leading_eq (i j k : ℕ) (hi : i ≤ 4) (hk : k ≤ 4)
    (a b p q r c : E) (u v : α → E) (h : ∀ x : α, ∀ s : E, Algebra.trace (ZMod 2) E
      (c * (eval i j k a b p q r (u x+s) (v x) + eval i j k a b p q r (u x) (v x) +
        eval i j k a b p q r s 0 + eval i j k a b p q r 0 0)) = 0) :
    (c^16) • u^(2^(i+4)) =
      (c*a)^8 • v^8 + (c*b)^16 • v^32 + (c*(r+p*a+q*b))^16 • v^16 +
      c^(2^(4-i)) • u^(2^(4-i)) + (c*a)^16 • (a • u + b • v)^(2^(k+4)) +
      (c*a^(2^k))^(2^(4-k)) • (a • u + b • v)^(2^(4-k)) := by
  funext x
  let z := a*u x+b*v x
  have he := coefficients i k hi hk (c*(u x)^(2^i)) (c*a*v x) (c*b*(v x)^2)
    (c*(r+p*a+q*b)*v x) (c*u x) (c*a*z^(2^k)) (c*a^(2^k)*z) (by
      intro s
      have hs := h x s
      rw [polar_left] at hs
      convert hs using 2
      dsimp only [z]
      rw [mul_pow a s]
      ring)
  simpa only [Pi.smul_apply, Pi.pow_apply, Pi.add_apply, smul_eq_mul, z,
    mul_pow, ← pow_mul, pow_add (2 : ℕ) i 4, pow_add (2 : ℕ) k 4] using! he

/-- A zero coefficient also handles the cases where the eliminated coordinate
has higher exponent but does not depend on this pivot. -/
lemma leading_mem (i j k : ℕ) (hlo : 2 ≤ i) (hi : i ≤ 4) (hk : k ≤ 4)
    (a b p q r c : E) (ha : k < i ∨ a = 0) (hc : c ≠ 0)
    (u v : α → E) (h : ∀ x : α, ∀ s : E, Algebra.trace (ZMod 2) E
      (c * (eval i j k a b p q r (u x+s) (v x) + eval i j k a b p q r (u x) (v x) +
        eval i j k a b p q r s 0 + eval i j k a b p q r 0 0)) = 0) :
    u^(2^(i+4)) ∈ lowerTerms u v (2^(i+4)) := by
  let M := lowerTerms u v (2^(i+4))
  have h32 : 32 < 2^(i+4) :=
    show 2^5 < 2^(i+4) from Nat.pow_lt_pow_right (by decide) (by omega)
  have bounded (l : ℕ) : 2^(4-l) < 2^(i+4) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have helim : (c*a)^16 • (a • u + b • v)^(2^(k+4)) ∈ M := by
    rcases ha with hlt | rfl
    · exact M.smul_mem _ (mix_power u v a b (Nat.pow_lt_pow_right (by decide) (by omega)))
    · simp
  apply (M.smul_mem_iff (pow_ne_zero 16 hc)).mp
  rw [leading_eq i j k hi hk a b p q r c u v h]
  exact M.add_mem (M.add_mem (M.add_mem (M.add_mem (M.add_mem
    (M.smul_mem _ (right_monomial u v (by omega)))
    (M.smul_mem _ (right_monomial u v h32)))
    (M.smul_mem _ (right_monomial u v (by omega))))
    (M.smul_mem _ (left_monomial u v (bounded i)))) helim)
    (M.smul_mem _ (mix_power u v a b (bounded k)))

end
end ExplicitRIP.Cubic.Plane
