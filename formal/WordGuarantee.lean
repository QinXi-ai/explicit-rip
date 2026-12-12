import WordResize
import RipSolution

/-! # Quantitative bounds for the actual program with fully enumerated frames -/

open Filter Finset ExplicitRIP.Statement ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open ExplicitRIP.Bounded.Schedule

namespace ExplicitRIP.Bounded.Construction

/-- A common exponent for the exact dyadic signs. -/
def shift (n : ℕ) : ℕ := Nat.log 2 (M n) / 2

theorem shift_eq (n : ℕ) : M n = 4 ^ shift n := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, M n = 4^w := four_power (J n) (F n) n
  have he : (4 : ℕ)^w = 2^(2*w) := by rw [pow_mul]; rfl
  unfold shift
  rw [hw,he,Nat.log_pow (by decide : 1 < 2),Nat.mul_div_cancel_left _ (by decide)]
  exact he.symm

theorem exact_entry (n : ℕ) (i : Fin (M n)) (j : Fin n) :
    Statement.matrix (table n) i j =
      if table n i j then ((2:ℂ)^shift n)⁻¹ else -((2:ℂ)^shift n)⁻¹ := by
  have hp : Real.sqrt (M n:ℝ) = (2:ℝ)^shift n := by
    conv_lhs => rw [shift_eq n]
    rw [Nat.cast_pow, show ((4:ℕ):ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2,
      pow_mul, Real.sqrt_sq (by positivity)]
  simp [Statement.matrix,hp]

theorem dyadic : Dyadic M table :=
  fun n ↦ ⟨shift n,shift_eq n,exact_entry n⟩

set_option exponentiation.threshold 960100 in
theorem guarantee : ∃ C : ℝ, 0 < C ∧
    Guarantee (Real.log ∘ Real.log) C M id Slow.order table := by
  obtain ⟨c,hc,hb⟩ := uniform
  have hd : 0 < multiplier := Slope.samplerM₂_pos _
  obtain ⟨_,hs,_,hfinal⟩ := Slow.signed_limits signs hd hc.le hb
  have hflat : ∀ᶠ n : ℕ in atTop,
      FlatRIP (Algorithm.normalize (table n)) (Slow.order n) (Slow.distortion c (M n)) := by
    obtain ⟨a,ha⟩ := eventually_atTop.mp hb
    filter_upwards [Slow.eventually_fit hd a] with n hn
    obtain ⟨hj,hf,hE,hm⟩ := hn
    refine (Slow.resizeColumns_rip hf (ha _ hj _ hE hm)).mono le_rfl ?_
    exact le_trans (div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity))
      ((Slow.col_shape hf).2.2.decay (B:=2*c+1) (by positivity))
  have hlim := gram_limit (A:=table) (k:=Slow.order) hs.decay hflat
  have ht := problem_nine.2.2.2.2
  have hC : 0 < 8*(2*c+1) := by positivity
  refine ⟨_,hC,hs.rows,hs.columns,hs.ratio,hlim,ht.exponent,ht.below,ht.above,
    fun n ↦ approximate_error (table n),?_⟩
  filter_upwards [hfinal,hflat,hs.small,
    (Slow.loglog_rows hs.rows).eventually (eventually_ge_atTop 0),
    hs.rows.eventually (eventually_gt_atTop 0)] with n hf h hs' hl hm
  have he := h.gramDelta_le (by unfold Slow.distortion; positivity)
  exact ⟨hf.2.proven.1.lower,hf.2.proven.1.upper,he,he.trans hs',h.unit_columns hm,
    sparse_energy_of_gramDelta_le le_rfl⟩

end ExplicitRIP.Bounded.Construction

#print axioms ExplicitRIP.Bounded.Construction.shift_eq
#print axioms ExplicitRIP.Bounded.Construction.exact_entry
#print axioms ExplicitRIP.Bounded.Construction.dyadic
#print axioms ExplicitRIP.Bounded.Construction.guarantee
