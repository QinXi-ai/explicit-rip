import ResizeAlgorithm
import RipSizes

/-! # Prescribed dimensions certified for the actual Boolean tables -/

open Filter

namespace ExplicitRIP.RipSize.Algorithm

variable {D : ℕ} {C : ℝ}

private lemma certify {j E M n : ℕ} (hC : 0 ≤ C) (hs : Shape j E M n)
    {S : Signs M n} (h : FlatRIP (normalize S) (baseK E) ((2*C+1)/(4:ℝ)^j)) :
    Result C M n ∧ FlatRIP (normalize S) (targetK M)
      (8*(2*C+1)*Real.log (M:ℝ)^(-1/224 : ℝ)) :=
  ⟨hs.result hC ⟨_,h⟩,h.mono hs.sparsity (hs.decay (by positivity))⟩

variable (A : ∀ j E : ℕ, BaseSigns j E) (hD : 0 < D) (hC : 0 ≤ C)
  (h : ∀ᶠ j : ℕ in atTop, ∀ E, minimum j ≤ E → increment D j ∣ E →
    FlatRIP (normalize (A j E)) (baseK E) (C/(4:ℝ)^j))

include hD hC h

theorem byRows_result :
    ∀ᶠ M : ℕ in atTop, Result C M (columns D M) ∧
      FlatRIP (normalize (byRows D M (A (level M) (exponent D M)))) (targetK M)
        (8*(2*C+1)*Real.log (M:ℝ)^(-1/224 : ℝ)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_fit hD a] with M hM
  obtain ⟨hj,hf,hE,hd⟩ := hM
  exact certify hC (row_shape hf).2 (byRows_rip hf hC (ha _ hj _ hE hd))

theorem byColumns_result :
    ∀ᶠ n : ℕ in atTop, IsSquare (rows D n) ∧ Result C (rows D n) n ∧
      FlatRIP (normalize (byColumns D n (A (level n) (exponent D n)))) (targetK (rows D n))
        (8*(2*C+1)*Real.log (rows D n:ℝ)^(-1/224 : ℝ)) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_fit hD a] with n hn
  obtain ⟨hj,hf,hE,hd⟩ := hn
  obtain ⟨_,hq,hs⟩ := col_shape hf
  refine ⟨hq,certify hC hs ((byColumns_rip hf (ha _ hj _ hE hd)).mono le_rfl ?_)⟩
  exact div_le_div_of_nonneg_right (by linarith only [hC]) (by positivity)

theorem resize_result :
    (∀ᶠ M : ℕ in atTop, Result C M (columns D M) ∧
      FlatRIP (normalize (byRows D M (A (level M) (exponent D M)))) (targetK M)
        (8*(2*C+1)*Real.log (M:ℝ)^(-1/224 : ℝ))) ∧
    (∀ᶠ n : ℕ in atTop, IsSquare (rows D n) ∧ Result C (rows D n) n ∧
      FlatRIP (normalize (byColumns D n (A (level n) (exponent D n)))) (targetK (rows D n))
        (8*(2*C+1)*Real.log (rows D n:ℝ)^(-1/224 : ℝ))) :=
  ⟨byRows_result A hD hC h,byColumns_result A hD hC h⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.byRows_result
#print axioms ExplicitRIP.RipSize.Algorithm.byColumns_result
#print axioms ExplicitRIP.RipSize.Algorithm.resize_result
