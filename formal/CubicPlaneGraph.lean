import CubicBase

/-! # Coordinates and polarization on an affine plane

A normal functional selects the last coordinate to eliminate. In the resulting
ordered coordinates the exponent of the eliminated variable is smaller than
that of each pivot on which it depends.
-/

namespace ExplicitRIP.Cubic.Plane
noncomputable section

variable {E : Type} [Field E]

private lemma normal (H : Submodule E (Fin 3 → E)) (hH : Module.finrank E H = 2) :
    ∃ A B C : E, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      ∀ x : Fin 3 → E, x ∈ H ↔ A * x 0 + B * x 1 + C * x 2 = 0 := by
  have htop : H < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h ↦ ?_
    rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hH
    contradiction
  obtain ⟨f, hf, hle⟩ := H.exists_le_ker_of_lt_top htop
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  rw [Module.finrank_pi, Fintype.card_fin] at hker
  have heq : H = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  let e : Fin 3 → Fin 3 → E := fun i ↦ Pi.single i 1
  have expand (x : Fin 3 → E) :
      f x = f (e 0) * x 0 + f (e 1) * x 1 + f (e 2) * x 2 := by
    have hx : x 0 • e 0 + x 1 • e 1 + x 2 • e 2 = x := by
      ext i
      fin_cases i <;> simp [e]
    calc
      f x = f (x 0 • e 0 + x 1 • e 1 + x 2 • e 2) := congrArg f hx.symm
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, mul_comm]
  refine ⟨f (e 0), f (e 1), f (e 2), ?_, fun x ↦ ?_⟩
  · by_contra! h
    apply hf
    apply LinearMap.ext
    intro x
    simp only [expand x, h.1, h.2.1, h.2.2, zero_mul, add_zero, LinearMap.zero_apply]
  · rw [heq, LinearMap.mem_ker, expand x]

variable [CharP E 2]

/-- The three possible pivot pairs, in the order (0,1), (0,2), (1,2). -/
lemma charts (H : Submodule E (Fin 3 → E)) (hH : Module.finrank E H = 2) :
    (∃ a b : E, ∀ x : Fin 3 → E, x ∈ H ↔ x 2 = a * x 0 + b * x 1) ∨
    (∃ a : E, ∀ x : Fin 3 → E, x ∈ H ↔ x 1 = a * x 0) ∨
    (∀ x : Fin 3 → E, x ∈ H ↔ x 0 = 0) := by
  obtain ⟨A, B, C, hn, h⟩ := normal H hH
  by_cases hC : C ≠ 0
  · left
    refine ⟨A/C, B/C, fun x ↦ ?_⟩
    rw [h x, CharTwo.add_eq_zero, eq_comm]
    conv_rhs => rw [← mul_right_inj' hC, mul_add, ← mul_assoc C (A/C),
      ← mul_assoc C (B/C), mul_div_cancel₀ _ hC, mul_div_cancel₀ _ hC]
  push Not at hC
  right
  by_cases hB : B ≠ 0
  · left
    refine ⟨A/B, fun x ↦ ?_⟩
    rw [h x, hC, zero_mul, add_zero, CharTwo.add_eq_zero, eq_comm]
    conv_rhs => rw [← mul_right_inj' hB, ← mul_assoc B (A/B), mul_div_cancel₀ _ hB]
  push Not at hB
  right
  have hA : A ≠ 0 := by simpa [hC, hB] using hn
  intro x
  simp [h x, hB, hC, hA]

/-- The restriction with free coordinates `u,v` and third coordinate `a*u+b*v`. -/
def eval (i j k : ℕ) (a b p q r u v : E) : E :=
  (p+u)*(q+v)*(r+(a*u+b*v)) + (p+u)^(2^i+1) +
    (q+v)^(2^j+1) + (r+(a*u+b*v))^(2^k+1)

omit [CharP E 2] in
lemma eval_swap (i j k : ℕ) (a b p q r u v : E) :
    eval i j k a b p q r u v = eval j i k b a q p r v u := by
  unfold eval
  rw [mul_comm (p+u) (q+v), add_comm (a*u) (b*v), add_right_comm _ ((p+u)^(2^i+1))]

private def diff (x y z w : E) : E := x + y + z + w

omit [CharP E 2] in
private lemma diff_add (x y z w a b c d : E) :
    diff (x+a) (y+b) (z+c) (w+d) = diff x y z w + diff a b c d := by
  unfold diff
  ac_rfl

private lemma four_eq_zero : (4 : E) = 0 := by
  rw [show (4 : E) = 2+2 from by norm_num, CharTwo.add_self_eq_zero]

private lemma diff_power (p u s : E) (i : ℕ) :
    diff ((p+(u+s))^(2^i+1)) ((p+u)^(2^i+1)) ((p+s)^(2^i+1)) (p^(2^i+1)) =
      u^(2^i)*s + u*s^(2^i) := by
  simp only [diff, pow_succ, add_pow_char_pow _ _ 2 i]
  ring_nf
  simp only [four_eq_zero, CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]

private lemma diff_product (a b p q r u v s : E) :
    diff ((p+(u+s))*(q+v)*(r+(a*(u+s)+b*v)))
      ((p+u)*(q+v)*(r+(a*u+b*v))) ((p+s)*q*(r+a*s)) (p*q*r) =
    a*v*s^2 + b*v^2*s + (r+p*a+q*b)*v*s := by
  unfold diff
  ring_nf
  simp only [four_eq_zero, CharTwo.two_eq_zero, mul_zero, add_zero, zero_add]

/-- Evaluating in one pivot direction isolates its largest Frobenius power. -/
lemma polar_left (i j k : ℕ) (a b p q r u v s : E) :
    eval i j k a b p q r (u+s) v + eval i j k a b p q r u v +
      eval i j k a b p q r s 0 + eval i j k a b p q r 0 0 =
    a*v*s^2 + b*v^2*s + (r+p*a+q*b)*v*s + (u^(2^i)*s + u*s^(2^i)) +
      ((a*u+b*v)^(2^k)*(a*s) + (a*u+b*v)*(a*s)^(2^k)) := by
  change diff _ _ _ _ = _
  simp only [eval, mul_zero, add_zero, diff_add, diff_power, diff_product]
  rw [show a*(u+s)+b*v = a*u+b*v+a*s by ring, diff_power]
  simp only [diff, CharTwo.add_self_eq_zero, zero_add, add_zero]

end
end ExplicitRIP.Cubic.Plane
