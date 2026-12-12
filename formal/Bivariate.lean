import BivariateBase

/-!
# Counting points by reduction in total degree

The coordinate functions u and v distinguish the points. Relations with
leading terms u^m and v^n reduce all monomials to the m-by-n rectangle.
Over a finite field, products of two univariate indicators then recover
the single-point functions. Everything takes place in the function space
on the points, so no polynomial quotient is needed.
-/

namespace ExplicitRIP.Cubic
noncomputable section

variable {E α : Type} [Field E] {m n : ℕ}

private def rectSpan (u v : α → E) (m n : ℕ) : Submodule E (α → E) :=
  Submodule.span E (Set.range fun ij : Fin m × Fin n ↦ u ^ ij.1.val * v ^ ij.2.val)

/-- Multiplication by a fixed function respects linear combinations. -/
private lemma mul_span_mem {S : Set (α → E)} {V : Submodule E (α → E)}
    {f g : α → E} (hf : f ∈ Submodule.span E S)
    (h : ∀ a ∈ S, a * g ∈ V) : f * g ∈ V := by
  induction hf using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => rw [zero_mul]; exact V.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact V.add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact V.smul_mem r ha

/-- An exponent outside the rectangle can be reduced even when terms
of smaller total degree have a larger exponent in the other variable. -/
private lemma monomial_mem_rect (u v : α → E) (hu : u^m ∈ lowerTerms u v m)
    (hv : v^n ∈ lowerTerms u v n) (i j : ℕ) : u^i * v^j ∈ rectSpan u v m n := by
  generalize hdeg : i + j = k
  induction k using Nat.strong_induction_on generalizing i j with
  | ind k ih =>
    have reduce {d a b : ℕ} {f : α → E} (hf : f ∈ lowerTerms u v d)
        (h : d + (a + b) = k) : f * (u^a * v^b) ∈ rectSpan u v m n := by
      refine mul_span_mem hf ?_
      rintro _ ⟨p, q, hpq, rfl⟩
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      exact ih ((p + a) + (q + b)) (by omega) _ _ rfl
    by_cases hi : m ≤ i
    · have h := reduce (a := i-m) (b := j) hu (by omega)
      rwa [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi] at h
    by_cases hj : n ≤ j
    · have h := reduce (a := i) (b := j-n) hv (by omega)
      rwa [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj] at h
    exact Submodule.subset_span
      ⟨(⟨i, Nat.lt_of_not_ge hi⟩, ⟨j, Nat.lt_of_not_ge hj⟩), rfl⟩

/-- Since the product of two monomials is a monomial, reduction gives
multiplicative closure of the rectangular span. -/
private lemma rect_mul_mem {u v : α → E}
    (hall : ∀ i j : ℕ, u^i * v^j ∈ rectSpan u v m n)
    {f g : α → E} (hf : f ∈ rectSpan u v m n) (hg : g ∈ rectSpan u v m n) :
    f * g ∈ rectSpan u v m n := by
  refine mul_span_mem hf ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [mul_comm]
  refine mul_span_mem hg ?_
  rintro _ ⟨⟨p, q⟩, rfl⟩
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  exact hall _ _

variable [Fintype E] [Fintype α]

/-- The factors in the product are indicators for equality of each
coordinate. Injectivity makes the product the indicator of one point. -/
private lemma rect_eq_top (u v : α → E)
    (hinj : Function.Injective (fun x ↦ (u x, v x)))
    (hall : ∀ i j : ℕ, u^i * v^j ∈ rectSpan u v m n) : rectSpan u v m n = ⊤ := by
  classical
  let V := rectSpan u v m n
  have h1 : (1 : α → E) ∈ V := by simpa using hall 0 0
  have hu : u ∈ V := by simpa using hall 1 0
  have hv : v ∈ V := by simpa using hall 0 1
  have hpow {w : α → E} (hw : w ∈ V) (k : ℕ) : w^k ∈ V := by
    induction k with
    | zero => rwa [pow_zero]
    | succ k ih => rw [pow_succ]; exact rect_mul_mem hall ih hw
  let δ (w : α → E) (x : α) := 1 - (w - w x • (1 : α → E)) ^ (Fintype.card E - 1)
  have hδ {w : α → E} (hw : w ∈ V) (x : α) : δ w x ∈ V :=
    V.sub_mem h1 (hpow (V.sub_mem hw (V.smul_mem _ h1)) _)
  have hδval (w : α → E) (x y : α) : δ w x y = if w y = w x then 1 else 0 := by
    simp only [δ, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    split
    · rename_i h
      rw [h, sub_self, zero_pow (Nat.sub_ne_zero_of_lt Fintype.one_lt_card), sub_zero]
    · rename_i h
      rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h), sub_self]
  refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
  rw [← Finset.univ_sum_single f]
  refine V.sum_mem fun x _ ↦ ?_
  have hx : Pi.single x (f x) = f x • (δ u x * δ v x) := by
    funext y
    rw [Pi.single_apply, Pi.smul_apply, Pi.mul_apply, hδval, hδval, smul_eq_mul]
    by_cases h : y = x
    · simp [h]
    by_cases hy : u y = u x
    · have hvy : v y ≠ v x := fun h' ↦ h (hinj (Prod.ext hy h'))
      simp [h, hvy]
    simp [h, hy]
  rw [hx]
  exact V.smul_mem _ (rect_mul_mem hall (hδ hu x) (hδ hv x))

/-- Two pure-power leading terms of degrees m and n allow at most m*n
distinct points satisfying both lower-degree relations. -/
theorem bivariate_card (u v : α → E) (hinj : Function.Injective (fun x ↦ (u x, v x)))
    {m n : ℕ} (hu : u^m ∈ lowerTerms u v m) (hv : v^n ∈ lowerTerms u v n) :
    Fintype.card α ≤ m*n := by
  have htop := rect_eq_top u v hinj (monomial_mem_rect u v hu hv)
  unfold rectSpan at htop
  simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] using
    finrank_le_of_span_eq_top htop

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.bivariate_card

