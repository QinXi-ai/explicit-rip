import SlopeScaleError

/-!
# Existence of the numerical parameters for a slope step

The bound C on the degree gap is absolute. A single threshold
slopeDecay e times m ≥ C + 1000 absorbs both floors, the ceiling,
all four-list size conditions and the padding loss.
-/

open Filter

namespace ExplicitRIP.Slope
noncomputable section

private lemma decay_budget {e m : ℝ} (hm : 0 ≤ e*m) :
    100 * (slopeDecay e*m) ≤ e*m := by
  unfold slopeDecay slopeSigma slopeGamma
  linarith only [hm]

/-- Even the shorter shift leaves four spare bits after both floors. -/
private lemma rounding_margin {e m u v : ℝ}
    (hm : 1000 ≤ slopeDecay e*m) (hu : e*m/200 < u+1) (hv : slopeSigma*u/2 < v+1) :
    slopeDecay e*m + 4 ≤ slopeSigma*v := by
  unfold slopeDecay slopeSigma slopeGamma at hm ⊢
  unfold slopeSigma slopeGamma at hv
  linarith only [hm, hu, hv]

/-- The first charge has a margin of at least 0.03em before rounding
and padding. -/
private lemma point_margin {r e C m ν u v : ℝ}
    (hr : r ≤ 1) (he : 0 < e) (hm : 0 ≤ m)
    (hpad : m ≤ 2*ν) (hgap : 2*ν ≤ m+C) (hlarge : C+1000 ≤ slopeDecay e*m)
    (hu : u ≤ e*m/200) (hv : 2*v ≤ u) :
    3*u + 2*v + (2*((r + 21*e/20)*ν) - (11*e/5)*ν + 3) + -r*m ≤
      -slopeDecay e*m - 2 := by
  have hp := mul_le_mul_of_nonneg_left hpad he.le
  have hd := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hpad)
  have hb := decay_budget (mul_nonneg he.le hm)
  have hc := mul_nonneg (slopeDecay_pos he).le hm
  linarith only [hp, hd, hb, hc, hu, hv, hgap, hlarge]

private lemma build_step_scale {r e : ℝ} (hr : slopeInitial ≤ r) (he : 0 < e)
    (hlo : 200*e ≤ r) (hhi : r + 140*e ≤ 1) {C m ν : ℕ}
    (hd : SlopeDegree m ν) (hmin : ∀ n : ℕ, SlopeDegree m n → ν ≤ n)
    (hgap : 2*ν ≤ m+C) (hC : C ≤ m) (hlarge : (C : ℝ)+1000 ≤ slopeDecay e*m) :
    ∃ (l l' N : ℕ) (W : ℝ), StepScale r e C (slopeDecay e) m ν l l' N W := by
  let l := ⌊e * m / 200⌋₊
  let l' := ⌊slopeSigma * l / 2⌋₊
  have hp := slopeSigma_pos
  have hp' : slopeSigma ≤ 1 := by norm_num [slopeSigma, slopeGamma]
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hν := Nat.cast_nonneg (α := ℝ) ν
  have hpad : (m : ℝ) ≤ 2*(ν : ℝ) := by exact_mod_cast hd.hpad
  have hgap' : 2*(ν : ℝ) ≤ m + (C : ℝ) := by exact_mod_cast hgap
  have hcm : 1000 ≤ slopeDecay e*m := by
    linarith only [hlarge, Nat.cast_nonneg (α := ℝ) C]
  have hbig : 400 ≤ e*ν := by
    have ha := decay_budget (mul_nonneg he.le hm)
    have hb := mul_le_mul_of_nonneg_left hpad he.le
    linarith only [ha, hb, hcm]
  have hu : (l : ℝ) ≤ e*m/200 := Nat.floor_le (by positivity)
  have hv : 2*(l' : ℝ) ≤ slopeSigma*l := by
    have h : (l' : ℝ) ≤ slopeSigma*l/2 := Nat.floor_le (by positivity)
    linarith only [h]
  have hv' : 2*(l' : ℝ) ≤ (l : ℝ) :=
    hv.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp')
  have hmargin : slopeDecay e*m + 4 ≤ slopeSigma*l' :=
    rounding_margin hcm (Nat.lt_floor_add_one _) (Nat.lt_floor_add_one _)
  have hlow : slopeDecay e*m + 4 ≤ (l' : ℝ) :=
    hmargin.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hp')
  have hlow' : 0 < (l' : ℝ) := by linarith only [hcm, hlow]
  have hchain : (l' : ℝ) ≤ (l : ℝ) := by linarith only [hv', hlow']
  have hr' := slopeInitial_pos.trans_le hr
  have he' : e ≤ 1 := by linarith only [hhi, hr']
  have hupper : (l : ℝ) ≤ (ν : ℝ) := by
    linarith only [hu, mul_le_mul_of_nonneg_right he' hm, hpad, hν]
  refine ⟨l, l', ⌈(2 : ℝ)^((r + 21*e/20)*ν)⌉₊, (2 : ℝ)^((11*e/5)*ν), ?_⟩
  refine {
    hν := hd.hν
    hpad := hd.hpad
    hgap := hgap
    hshort := by omega
    hl := Nat.cast_pos.mp (hlow'.trans_le hchain)
    hl' := Nat.cast_pos.mp hlow'
    hlu := Nat.cast_le.mp hupper
    hlu' := Nat.cast_le.mp (hchain.trans hupper)
    hll := by linarith only [hlow, hchain]
    hll' := by linarith only [hlow]
    sizes := hd.list_sizes hr he hlo hhi hbig
    heavy := list_heavy he ν
    error := ?_
    degree := hd
    minimal := hmin
    left_eq := rfl
    right_eq := rfl
    list_eq := rfl
    loss_eq := rfl }
  apply step_error_of_margins
  · positivity
  · linarith only [mul_le_mul_of_nonneg_right hlo hν, mul_nonneg he.le hν]
  · exact point_margin (by linarith only [he, hhi]) he hm hpad hgap' hlarge hu hv'
  · linarith only [hv, hlow]
  · linarith only [hmargin]

/-- A single additive gap works for every admissible entropy rate and
increment. The threshold is explicit in the gap and the decay rate. -/
theorem uniform_step_scale :
    ∃ C : ℕ, ∀ {r e : ℝ}, slopeInitial ≤ r → 0 < e → 200*e ≤ r → r + 140*e ≤ 1 →
      ∀ {m : ℕ}, C ≤ m → (C : ℝ)+1000 ≤ slopeDecay e*m →
        ∃ (ν l l' N : ℕ) (W : ℝ), StepScale r e C (slopeDecay e) m ν l l' N W := by
  obtain ⟨C, hC⟩ := bounded_slope_degree
  refine ⟨C, ?_⟩
  intro r e hr he hlo hhi m hcm hlarge
  obtain ⟨ν, hd, hmin, hgap⟩ := hC m
  exact ⟨ν, build_step_scale hr he hlo hhi hd hmin hgap hcm hlarge⟩

/-- At any fixed admissible step all the required numerical and
field-size conditions hold for all sufficiently large input lengths. -/
theorem eventually_step_scale {r e : ℝ} (hr : slopeInitial ≤ r) (he : 0 < e)
    (hlo : 200*e ≤ r) (hhi : r + 140*e ≤ 1) :
    ∃ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∃ (ν l l' N : ℕ) (W : ℝ), StepScale r e C c m ν l l' N W := by
  obtain ⟨C, hC⟩ := uniform_step_scale
  have ht : Tendsto (fun m : ℕ ↦ slopeDecay e * m) atTop atTop :=
    Tendsto.const_mul_atTop (slopeDecay_pos he) tendsto_natCast_atTop_atTop
  refine ⟨C, slopeDecay e, slopeDecay_pos he, ?_⟩
  filter_upwards [eventually_ge_atTop C, ht.eventually (eventually_ge_atTop ((C : ℝ)+1000))]
    with m hcm hlarge
  exact hC hr he hlo hhi hcm hlarge

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.uniform_step_scale
#print axioms ExplicitRIP.Slope.eventually_step_scale
