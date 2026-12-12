import SlopeScaleBase

/-!
# Binary field degrees with no small prime divisor

The factorial construction only bounds gaps. We take the least admissible
degree, as in the sampler, and control every proper subfield by factoring
the ambient binary dimension through it.
-/

open Module

namespace ExplicitRIP.Slope
noncomputable section

/-- A number one above a multiple of D! avoids all primes up to D. -/
private lemma degree_candidate (m D : ℕ) :
    ∃ ν : ℕ, 1 < ν ∧ m ≤ 2*ν ∧ 2*ν ≤ m + (2*D.factorial + 2) ∧
      ∀ p : ℕ, p.Prime → p ∣ ν → D < p := by
  let k := D.factorial
  let q := m / (2*k) + 1
  have hk : 0 < k := Nat.factorial_pos D
  have hq : 0 < q := Nat.succ_pos _
  have hlo : m < 2 * (k*q) := by
    rw [← mul_assoc]
    exact Nat.lt_mul_div_succ m (by positivity)
  have hhi : 2 * (k*q) ≤ m + 2*k := by
    unfold q
    rw [← mul_assoc, mul_add, mul_one, mul_comm (2*k) (m / (2*k))]
    exact Nat.add_le_add_right (Nat.div_mul_le_self m (2*k)) _
  refine ⟨k*q+1, by have := Nat.mul_pos hk hq; omega, by omega, ?_, ?_⟩
  · change 2 * (k*q+1) ≤ m + (2*k + 2)
    omega
  · intro p hp hpd
    by_contra! h
    have hpk : p ∣ k := Nat.dvd_factorial hp.pos h
    have hpkq := hpk.trans (Nat.dvd_mul_right k q)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpkq).mpr hpd)

/-- The first admissible degree exceeds half the input length by a
bounded amount, uniformly over all input lengths. -/
theorem bounded_slope_degree :
    ∃ C : ℕ, ∀ m : ℕ, ∃ ν : ℕ, SlopeDegree m ν ∧
      (∀ n : ℕ, SlopeDegree m n → ν ≤ n) ∧ 2*ν ≤ m+C := by
  classical
  let D := ⌊4 / slopeInitial⌋₊
  refine ⟨2 * D.factorial + 2, fun m ↦ ?_⟩
  obtain ⟨v, hv, hlo, hhi, hp⟩ := degree_candidate m D
  have hv' : SlopeDegree m v := ⟨hv, hlo, fun p h h' ↦ Nat.lt_of_floor_lt (hp p h h')⟩
  have hex : ∃ n : ℕ, SlopeDegree m n := ⟨v, hv'⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ h ↦ Nat.find_min' hex h,
    (Nat.mul_le_mul_left 2 (Nat.find_min' hex hv')).trans hhi⟩

/-- A proper subfield has extension degree different from one. -/
private lemma proper_degree_ne_one {F : Type} [Field F] (K : Subfield F) (hne : K ≠ ⊤) :
    finrank K F ≠ 1 := by
  intro h
  apply hne
  apply top_le_iff.mp
  intro x _
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' (K := K) (1 : F) one_ne_zero).mp h x
  change (a : F) * 1 = x at ha
  rw [mul_one] at ha
  exact ha ▸ a.property

/-- In any field of order 2^ν, each proper subfield has order at most
2 to the power (slopeInitial / 4) ν. -/
theorem SlopeDegree.proper_card {m ν : ℕ} (h : SlopeDegree m ν)
    {F : Type} [Field F] [Fintype F] [CharP F 2] (hf : Fintype.card F = 2^ν)
    (K : Subfield F) (hne : K ≠ ⊤) :
    (Nat.card K : ℝ) ≤ (2 : ℝ)^((slopeInitial/4) * ν) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hk := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hk
  have hF := Module.natCard_eq_pow_finrank (K := K) (V := F)
  rw [Nat.card_eq_fintype_card (α := F), hf, hk, ← pow_mul] at hF
  have ht := (Nat.pow_right_inj (by decide : 1 < 2)).mp hF.symm
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (proper_degree_ne_one K hne)
  have hdiv : p ∣ ν := ht ▸ hpd.trans (Nat.dvd_mul_left _ (finrank (ZMod 2) K))
  have hp' : (p : ℝ) ≤ finrank K F := Nat.cast_le.mpr (Nat.le_of_dvd Module.finrank_pos hpd)
  have hd : 4 ≤ slopeInitial * (finrank K F : ℝ) :=
    ((div_lt_iff₀' slopeInitial_pos).mp ((h.hprime p hp hdiv).trans_le hp')).le
  rw [hk, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← ht, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hd
    (Nat.cast_nonneg (α := ℝ) (finrank (ZMod 2) K))]

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.bounded_slope_degree
#print axioms ExplicitRIP.Slope.SlopeDegree.proper_card
