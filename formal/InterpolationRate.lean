import Interpolation
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the interpolation count to a projection rate

Choose r one above the floor of H^(1−6Γ), then choose the first j with
A < r^(j+1). Thus r^j ≤ A for nonempty lists. These choices avoid
logarithms and give the same exponents as the logarithmic thresholds.
The sole growth condition for the final step is 2+2m² ≤ H^(2Γ).
-/

open Finset Real

namespace ExplicitRIP.Interpolation
noncomputable section

variable {H m N A B j r : ℕ} {Γ : ℝ}

private lemma width (hH : 1 < H) (hΓ : 0 < Γ) :
    ∃ r : ℕ, 0 < r ∧ r ≤ H ∧ (↑(r-1) : ℝ) ≤ (H : ℝ)^(1-6*Γ) ∧
      (H : ℝ)^(1-6*Γ) < r := by
  let x := (H : ℝ)^(1-6*Γ)
  have hH' : (1 : ℝ) < H := by exact_mod_cast hH
  have hx : 0 ≤ x := by unfold x; positivity
  have hlt : x < H := by
    calc
      _ < (H : ℝ)^(1 : ℝ) := rpow_lt_rpow_of_exponent_lt hH' (by linarith)
      _ = _ := rpow_one _
  refine ⟨⌊x⌋₊+1, Nat.succ_pos _, (Nat.floor_lt hx).mpr hlt, Nat.floor_le hx, ?_⟩
  simpa using Nat.lt_floor_add_one x

private lemma choose_level (hA : 0 < A) (hlt : A < r^m) :
    ∃ j < m, r^j ≤ A ∧ A < r^(j+1) := by
  have he : ∃ n, A < r^n := ⟨m, hlt⟩
  have hk := Nat.find_spec he
  have hk0 : Nat.find he ≠ 0 := by
    intro h
    rw [h, pow_zero] at hk
    omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hle : Nat.find he ≤ m := Nat.find_min' he hlt
  refine ⟨j, by omega, le_of_not_gt (Nat.find_min he (by omega : j < Nat.find he)), ?_⟩
  rwa [hj] at hk

private lemma enough_levels (hH : (1 : ℝ) < H) (hm : 2 ≤ m) (hΓ : 0 < Γ)
    (hwide : (H : ℝ)^(1-6*Γ) < r)
    (hA : (A : ℝ) ≤ (H : ℝ)^m * (H : ℝ)^(-(9*Γ*m))) : A < r^m := by
  have hp := zero_lt_one.trans hH
  have h : (A : ℝ) < (r : ℝ)^m := by
    refine hA.trans_lt (lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hwide
      (rpow_nonneg hp.le _) (by omega : m ≠ 0)))
    rw [← rpow_mul_natCast hp.le, ← rpow_natCast (H : ℝ) m, ← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hH.le (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  exact_mod_cast h

private lemma level_cost (hH : (1 : ℝ) < H) (hm : 2 ≤ m) (hΓ : 0 < Γ)
    (hwide : (H : ℝ)^(1-6*Γ) < r) (hj : j < m) (hrj : r^j ≤ A)
    (hA : (A : ℝ) ≤ N * (H : ℝ)^(-(9*Γ*m))) :
    (H : ℝ)^j ≤ N * (H : ℝ)^(-(6*Γ)) := by
  have hp := zero_lt_one.trans hH
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj.le
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcost : ((H : ℝ)^(1-6*Γ))^j ≤ (A : ℝ) :=
    (pow_le_pow_left₀ (rpow_nonneg hp.le _) hwide.le _).trans (by exact_mod_cast hrj)
  calc
    _ = ((H : ℝ)^(1-6*Γ))^j * (H : ℝ)^(6*Γ*j) := by
      rw [← rpow_mul_natCast hp.le, ← rpow_add hp, ← rpow_natCast (H : ℝ) j]
      exact congrArg (fun e : ℝ ↦ (H : ℝ)^e) (by ring)
    _ ≤ (N * (H : ℝ)^(-(9*Γ*m))) * (H : ℝ)^(6*Γ*j) :=
      mul_le_mul_of_nonneg_right (hcost.trans hA) (rpow_nonneg hp.le _)
    _ ≤ _ := by
      rw [mul_assoc, ← rpow_add hp]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact rpow_le_rpow_of_exponent_le hH.le (by nlinarith only [hj', hm', hΓ])

private lemma total_cost (hH : (1 : ℝ) < H) (hj : j < m)
    (hsize : 2 + 2*(m : ℝ)^2 ≤ (H : ℝ)^(2*Γ))
    (hlevel : (H : ℝ)^j ≤ N * (H : ℝ)^(-(6*Γ)))
    (hwidth : (↑(r-1) : ℝ) ≤ (H : ℝ)^(1-6*Γ)) :
    (H : ℝ)^j * H + N * ((1+2*(m : ℝ)*j)*↑(r-1)) ≤
      (H : ℝ)^(-(4*Γ)) * (H*N : ℝ) := by
  have hp := zero_lt_one.trans hH
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj.le
  have hdeg : 1+2*(m : ℝ)*j ≤ 1+2*(m : ℝ)^2 := by
    rw [sq, ← mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hj' (by positivity)) _
  calc
    _ ≤ (N * (H : ℝ)^(-(6*Γ))) * H +
        N * ((1+2*(m : ℝ)^2) * (H : ℝ)^(1-6*Γ)) :=
      add_le_add (mul_le_mul_of_nonneg_right hlevel hp.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul hdeg hwidth (by positivity) (by positivity))
          (Nat.cast_nonneg _))
    _ = (2 + 2*(m : ℝ)^2) * (H : ℝ)^(-(6*Γ)) * (H*N : ℝ) := by
      rw [sub_eq_add_neg, rpow_add hp, rpow_one]
      ring
    _ ≤ (H : ℝ)^(2*Γ) * (H : ℝ)^(-(6*Γ)) * (H*N : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsize (rpow_nonneg hp.le _)) (by positivity)
    _ = _ := by rw [← rpow_add hp, show 2*Γ + -(6*Γ) = -(4*Γ) by ring]

/-- A quantitative version of the projection estimate. Here A is the
total list size, N the number of inputs and B the number of hits. -/
theorem rate_of_hit_bound (hH : 1 < H) (hm : 2 ≤ m) (hΓ : 0 < Γ)
    (hsize : 2 + 2*(m : ℝ)^2 ≤ (H : ℝ)^(2*Γ))
    (hA : (A : ℝ) ≤ min ((H : ℝ)^m) (N : ℝ) * (H : ℝ)^(-(9*Γ*m)))
    (hzero : A = 0 → B = 0)
    (hcount : ∀ j r : ℕ, j ≤ m → 0 < r → r ≤ H → A < r^(j+1) →
      B ≤ H^j * H + N * ((1+2*m*j)*(r-1))) :
    (B : ℝ) ≤ (H : ℝ)^(-(4*Γ)) * (H*N : ℝ) := by
  by_cases ha : A = 0
  · rw [hzero ha, Nat.cast_zero]
    positivity
  have hH' : (1 : ℝ) < H := by exact_mod_cast hH
  obtain ⟨r, hr, hrH, hwidth, hwide⟩ := width hH hΓ
  have hb : 0 ≤ (H : ℝ)^(-(9*Γ*m)) := by positivity
  have hl := enough_levels hH' hm hΓ hwide
    (hA.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb))
  obtain ⟨j, hj, hrj, hAr⟩ := choose_level (Nat.pos_of_ne_zero ha) hl
  have hc := level_cost hH' hm hΓ hwide hj hrj
    (hA.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hb))
  refine le_trans ?_ (total_cost hH' hj hsize hc hwidth)
  exact_mod_cast hcount j r hj.le hr hrH hAr

/-- The fixed exponent Γ for D = 3200. -/
def projectionGamma : ℝ := 1 / (1000 * 3200)

theorem list_threshold {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (he : T^3200 = H^m) :
    T^(-(9 : ℝ)/1000) = H^(-(9*projectionGamma*m)) := by
  rw [show -(9*projectionGamma*(m : ℝ)) = (m : ℝ) * -(9*projectionGamma) by ring,
    rpow_natCast_mul hH, ← he, ← rpow_natCast_mul hT]
  unfold projectionGamma
  norm_num

section Lists
variable {F U Y : Type} [Fintype F] [Nontrivial F] [DecidableEq Y]

/-- Normalize a uniform hit estimate, including the case of empty lists. -/
theorem projection_rate (project : U → F → Y) (S : Finset U) (hS : S.Nonempty)
    (D : F → Finset Y) (hm : 2 ≤ m) (hΓ : 0 < Γ)
    (hsize : 2 + 2*(m : ℝ)^2 ≤ (Fintype.card F : ℝ)^(2*Γ))
    (hA : (↑(∑ z, (D z).card) : ℝ) ≤ min ((Fintype.card F : ℝ)^m) (S.card : ℝ) *
      (Fintype.card F : ℝ)^(-(9*Γ*m)))
    (hcount : ∀ j r : ℕ, j ≤ m → 0 < r → r ≤ Fintype.card F →
      (∑ z, (D z).card) < r^(j+1) →
      ∑ z, (S.filter fun x ↦ project x z ∈ D z).card ≤
        Fintype.card F^j * Fintype.card F + S.card * ((1+2*m*j)*(r-1))) :
    (↑(∑ z, (S.filter fun x ↦ project x z ∈ D z).card) : ℝ) /
      ((Fintype.card F : ℝ) * S.card) ≤ (Fintype.card F : ℝ)^(-(4*Γ)) := by
  have hpos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  apply (div_le_iff₀ (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hpos)).mpr
  refine rate_of_hit_bound Fintype.one_lt_card hm hΓ hsize hA ?_ hcount
  intro ha
  have hempty : ∀ z, D z = ∅ := fun z ↦ card_eq_zero.mp (sum_eq_zero_iff.mp ha z (mem_univ _))
  simp [hempty]

/-- Projection rate H^(-4Γ) from the original list budget min(q,N) T^(-.009)
when q = T^3200 = H^m. -/
theorem projection_rate_at_T (project : U → F → Y) (S : Finset U) (hS : S.Nonempty)
    (D : F → Finset Y) (hm : 2 ≤ m) {T : ℝ} (hT : 0 ≤ T)
    (he : T^3200 = (Fintype.card F : ℝ)^m)
    (hsize : 2 + 2*(m : ℝ)^2 ≤ (Fintype.card F : ℝ)^(2*projectionGamma))
    (hA : (↑(∑ z, (D z).card) : ℝ) ≤ min (T^3200) (S.card : ℝ) * T^(-(9 : ℝ)/1000))
    (hcount : ∀ j r : ℕ, j ≤ m → 0 < r → r ≤ Fintype.card F →
      (∑ z, (D z).card) < r^(j+1) →
      ∑ z, (S.filter fun x ↦ project x z ∈ D z).card ≤
        Fintype.card F^j * Fintype.card F + S.card * ((1+2*m*j)*(r-1))) :
    (↑(∑ z, (S.filter fun x ↦ project x z ∈ D z).card) : ℝ) /
      ((Fintype.card F : ℝ) * S.card) ≤
        (Fintype.card F : ℝ)^(-(4*projectionGamma)) := by
  rw [he, list_threshold (Nat.cast_nonneg _) hT he] at hA
  exact projection_rate project S hS D hm (by unfold projectionGamma; norm_num) hsize hA hcount

end Lists

open Filter Asymptotics

/-- The finite growth condition follows whenever m and H diverge and
log m is little-o of log H, along any common parameter filter. -/
theorem eventually_projection_size {ι : Type*} {l : Filter ι} {M : ι → ℕ} {H : ι → ℝ}
    (hM : Tendsto M l atTop) (hH : Tendsto H l atTop)
    (ho : (fun i ↦ log (M i : ℝ)) =o[l] (fun i ↦ log (H i))) (hΓ : 0 < Γ) :
    ∀ᶠ i in l, 2 ≤ M i ∧ 2 + 2*(M i : ℝ)^2 ≤ (H i)^(2*Γ) := by
  filter_upwards [tendsto_atTop.mp hM 2, tendsto_atTop.mp hH 1,
    ho.def (half_pos hΓ)] with i hm hh hlog
  have hm' : (2 : ℝ) ≤ M i := by exact_mod_cast hm
  have h1 : (1 : ℝ) ≤ M i := by linarith
  have hp := zero_lt_one.trans_le hh
  rw [norm_of_nonneg (log_nonneg h1), norm_of_nonneg (log_nonneg hh)] at hlog
  refine ⟨hm, ?_⟩
  calc
    _ ≤ (M i : ℝ)^4 := by nlinarith [sq_nonneg ((M i : ℝ)^2 - 2)]
    _ ≤ _ := by
      apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hp _)).mp
      rw [log_pow, log_rpow hp]
      push_cast
      linarith only [hlog]

end
end ExplicitRIP.Interpolation

#print axioms ExplicitRIP.Interpolation.rate_of_hit_bound
#print axioms ExplicitRIP.Interpolation.list_threshold
#print axioms ExplicitRIP.Interpolation.projection_rate
#print axioms ExplicitRIP.Interpolation.projection_rate_at_T
#print axioms ExplicitRIP.Interpolation.eventually_projection_size

