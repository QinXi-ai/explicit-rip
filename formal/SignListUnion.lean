import SignListMean

/-!
# Simultaneous control over all signed supports

Each support S has exactly 2^|S| sign assignments. Summing the individual
failure bounds over nonempty supports gives (1+q)^K-1 with
q = 2 exp(-8(1+log K)). This is strictly smaller than one for every K ≥ 1.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

private lemma total_bound {K : ℕ} (hK : 0 < K) :
    (2*exp (-8 * loss K) + 1)^K < 2 := by
  let q := 2 * exp (-8 * loss K)
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hlog : 0 ≤ log (K : ℝ) := log_nonneg (by exact_mod_cast hK)
  have hb : 4 * (K : ℝ) < exp (8 * loss K) := by
    calc
      _ < exp 8 * (K : ℝ) :=
        mul_lt_mul_of_pos_right (by linarith only [add_one_le_exp 8]) hk
      _ = exp (8 + log K) := by rw [exp_add, exp_log hk]
      _ ≤ _ := exp_le_exp.mpr (by unfold loss; linarith only [hlog])
  have hq : (K : ℝ) * q < 1/2 := by
    unfold q
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_lt_iff₀ (exp_pos _)]
    linarith only [hb]
  have hpos : 0 < q := by unfold q; positivity
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ q+1) (add_one_le_exp q) K).trans_lt ?_
  rw [← exp_natCast_mul, ← lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  exact hq.trans_le (by linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)])

variable {X Ω : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Ω] [Nonempty Ω]

private lemma support_sum :
    ∑ S ∈ (univ : Finset X).powerset.erase ∅,
      (2 * exp (-8 * loss (Fintype.card X)))^S.card < 1 := by
  let q := 2 * exp (-8 * loss (Fintype.card X))
  have hp : ∑ S ∈ (univ : Finset X).powerset, q^S.card = (q+1)^(Fintype.card X) := by
    simpa only [prod_const, one_pow, mul_one, card_univ] using
      (prod_add (fun _ : X ↦ q) (fun _ ↦ (1 : ℝ)) univ).symm
  rw [← add_sum_erase _ _ (show (∅ : Finset X) ∈ (univ : Finset X).powerset by simp),
    card_empty, pow_zero] at hp
  have ht : (q+1)^Fintype.card X < 2 := total_bound Fintype.card_pos
  change ∑ S ∈ (univ : Finset X).powerset.erase ∅, q^S.card < 1
  linarith only [hp,ht]

/-- The probability space can be any nonempty finite set. All tests use
one common point of this space, with no independence between tests. -/
theorem simultaneous (bad : ∀ S : Finset X, (S → Bool) → Ω → Prop)
    [∀ S b, DecidablePred (bad S b)]
    (hb : ∀ S : Finset X, S.Nonempty → ∀ b : S → Bool,
      avg (fun ω ↦ if bad S b ω then (1 : ℝ) else 0) ≤
        exp (-8 * (S.card : ℝ) * loss (Fintype.card X))) :
    ∃ ω, ∀ S : Finset X, S.Nonempty → ∀ b, ¬ bad S b ω := by
  let A := (univ : Finset X).powerset.erase ∅
  let Z (S : Finset X) (ω : Ω) := ∑ b : S → Bool, if bad S b ω then (1 : ℝ) else 0
  have hz (S : Finset X) (hS : S ∈ A) :
      avg (Z S) ≤ (2 * exp (-8 * loss (Fintype.card X)))^S.card := by
    have hs := ne_empty_iff_nonempty.mp (mem_erase.mp hS).1
    unfold Z
    rw [avg_sum univ (fun b ω ↦ if bad S b ω then (1 : ℝ) else 0)]
    refine (sum_le_sum fun b _ ↦ hb S hs b).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← exp_natCast_mul]
    congr 2
    ring
  have hav : avg (fun ω ↦ ∑ S ∈ A, Z S ω) < 1 := by
    rw [avg_sum A Z]
    exact lt_of_le_of_lt (sum_le_sum hz) support_sum
  by_contra! h
  have hpt (ω : Ω) : 1 ≤ ∑ S ∈ A, Z S ω := by
    obtain ⟨S,hS,b,hbad⟩ := h ω
    have hnon (T : Finset X) (c : T → Bool) :
        (0 : ℝ) ≤ if bad T c ω then 1 else 0 := by split <;> norm_num
    have hmem : S ∈ A := mem_erase.mpr ⟨hS.ne_empty, mem_powerset.mpr (subset_univ _)⟩
    refine le_trans ?_ (single_le_sum (f := fun T ↦ Z T ω)
      (fun T _ ↦ sum_nonneg (fun c _ ↦ hnon T c)) hmem)
    exact (ite_eq_left hbad).symm.trans_le (single_le_sum (fun c _ ↦ hnon S c) (mem_univ b))
  have hle := avg_mono hpt
  rw [avg_const] at hle
  exact hav.not_ge hle

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.simultaneous

