import RipBudgetsDimensions

/-! # Integral inputs for the sampler, pencil and modulation theorems -/

open Filter ExplicitRIP.Slope

namespace ExplicitRIP.RipSize

/-- Conditions on the level and the common extension length, independent of
the fields, alphabets, signs and sparse vector being tested. -/
structure Admissible (j E : ℕ) : Prop where
  level : 4 ≤ j
  size : minimum j ≤ E
  multiple : increment (samplerM₂ 4459) j ∣ E
  sampler : samplerM₂ 4459 ≤ batch j

lemma batch_ge (j : ℕ) : j ≤ batch j :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

lemma minimum_ge (j : ℕ) : j ≤ minimum j :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem eventually_admissible : ∀ᶠ j : ℕ in atTop, ∀ E : ℕ, minimum j ≤ E →
    increment (samplerM₂ 4459) j ∣ E → Admissible j E := by
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop (samplerM₂ 4459)] with j hj hbig
  exact fun E hE hd ↦ ⟨hj, hE, hd, hbig.trans (batch_ge j)⟩

variable {j E : ℕ}

lemma Admissible.pos (a : Admissible j E) : 0 < j := lt_of_lt_of_le (by decide) a.level

lemma Admissible.E_pos (a : Admissible j E) : 0 < E :=
  lt_of_lt_of_le (by unfold minimum; positivity) a.size

lemma Admissible.data (a : Admissible j E) :
    ∃ t : ℕ, E = increment (samplerM₂ 4459) j * t ∧
      m j E = b j * samplerM₂ 4459 * t ∧ n₀ j E = 80*j * samplerM₂ 4459 * t := by
  obtain ⟨t,ht⟩ := a.multiple
  refine ⟨t,ht,?_,?_⟩
  · have he : E = (800 * batch j * samplerM₂ 4459 * t) * j := by rw [ht, increment]; ring
    rw [m, he, Nat.mul_div_cancel _ a.pos, b, samplerB]
    ring
  · have he : E = (80*j * samplerM₂ 4459 * t) * (10 * batch j) := by rw [ht, increment]; ring
    rw [n₀, he, Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (batch_pos j))]

lemma Admissible.n₀_mul (a : Admissible j E) : 10 * batch j * n₀ j E = E := by
  obtain ⟨t,ht,_,hu⟩ := a.data
  rw [hu, ht, increment]
  ring

lemma Admissible.sampler_dvd (a : Admissible j E) : samplerM₂ 4459 ∣ n₀ j E := by
  obtain ⟨t,_,_,hu⟩ := a.data
  exact ⟨80*j*t, by rw [hu]; ring⟩

lemma Admissible.sampler₁_dvd (a : Admissible j E) : samplerM₁ 4459 ∣ n₀ j E :=
  (dvd_mul_right _ 3200000).trans a.sampler_dvd

lemma Admissible.m_dvd (a : Admissible j E) : b j * samplerM₂ 4459 ∣ m j E := by
  obtain ⟨t,_,hm,_⟩ := a.data
  exact ⟨t,hm⟩

lemma Admissible.d_eq (a : Admissible j E) : b j * n₀ j E = d E := by
  calc
    _ = 320000 * (10 * batch j * n₀ j E) := by unfold b samplerB; ring
    _ = _ := by rw [a.n₀_mul]; rfl

lemma Admissible.field_degree (a : Admissible j E) : 80*j * m j E = d E := by
  obtain ⟨t,_,hm,hu⟩ := a.data
  rw [← a.d_eq, hm, hu]
  ring

lemma Admissible.field_card (a : Admissible j E) : Q j ^ m j E = q E := by
  rw [Q_bits, ← pow_mul, a.field_degree, q]

lemma Admissible.input_size (a : Admissible j E) : batch j ^ 5 ≤ n₀ j E := by
  rw [n₀, Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (batch_pos j))]
  refine le_trans ?_ a.size
  calc
    batch j ^ 5 * (10 * batch j) = 10 * batch j ^ 6 := by ring
    _ ≤ 2^4 * batch j ^ 6 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by
      rw [batch, minimum, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by have := a.pos; omega)

lemma Admissible.color_bits (a : Admissible j E) :
    batch j ^ 4 ≤ n₀ j E / samplerM₂ 4459 :=
  sampler_length a.input_size (samplerM₂_pos _) a.sampler

lemma Admissible.color_ratio (a : Admissible j E) :
    n₀ j E / samplerM₁ 4459 = n₀ j E / samplerM₂ 4459 * 3200000 := by
  obtain ⟨t,ht⟩ := a.sampler_dvd
  rw [ht, Nat.mul_div_cancel_left _ (samplerM₂_pos _), samplerM₂, mul_assoc,
    Nat.mul_div_cancel_left _ (samplerM₁_pos _), mul_comm]

lemma Admissible.q_sampler (a : Admissible j E) :
    Q j ^ m j E = 2^(samplerB (batch j)*n₀ j E) := by
  rw [a.field_card, q, ← a.d_eq, b]

lemma Admissible.V_card (a : Admissible j E) {F : Type} [Fintype F]
    (hF : Fintype.card F = Q j) : Fintype.card (Fin (m j E) → F) = q E := by
  rw [Fintype.card_fun, Fintype.card_fin, hF, a.field_card]

lemma Admissible.free_card (a : Admissible j E) {F : Type} [Fintype F]
    (hF : Fintype.card F = Q j) :
    Fintype.card ((Fin (m j E) → F) × (Fin (m j E) → F)) = 2^(6400*(100*E)) := by
  rw [Fintype.card_prod, a.V_card hF, q, d, ← pow_add]
  congr 1
  omega

end ExplicitRIP.RipSize

#print axioms ExplicitRIP.RipSize.eventually_admissible
#print axioms ExplicitRIP.RipSize.Admissible.q_sampler
#print axioms ExplicitRIP.RipSize.Admissible.free_card
