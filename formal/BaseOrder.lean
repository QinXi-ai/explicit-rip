import ExplicitAlgorithm

/-! # The original base order is preserved in both dimension rules -/

open Filter

namespace ExplicitRIP.RipSize.Algorithm

def order (x : ℕ) := baseK (exponent multiplier x)
def Slow.order (x : ℕ) := baseK (Slow.exponent multiplier x)

variable {C : ℝ}

theorem TableFamily.preserves (ht : TableFamily C) (hc : 0 < C) :
    ∀ᶠ x : ℕ in atTop,
      FlatRIP (normalize (fromRows x)) (order x) (distortion C x) ∧
      FlatRIP (normalize (fromColumns x)) (order x) (distortion C (rows multiplier x)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_fit (D := multiplier) (Slope.samplerM₂_pos _) k] with x hx
  obtain ⟨hj,hf,hE,hd⟩ := hx
  have hr := hk _ hj _ hE hd
  refine ⟨(resizeRows_rip hf hc.le hr).mono le_rfl ((row_shape hf).2.decay (by positivity)),
    (resizeColumns_rip hf hr).mono le_rfl ?_⟩
  exact le_trans (div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity))
    ((col_shape hf).2.2.decay (B:=2*C+1) (by positivity))

theorem TableFamily.slow_preserves (ht : TableFamily C) (hc : 0 < C) :
    ∀ᶠ x : ℕ in atTop,
      FlatRIP (normalize (Slow.fromRows x)) (Slow.order x) (Slow.distortion C x) ∧
      FlatRIP (normalize (Slow.fromColumns x)) (Slow.order x)
        (Slow.distortion C (Slow.rows multiplier x)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp ht
  filter_upwards [Slow.eventually_fit (D := multiplier) (Slope.samplerM₂_pos _) k] with x hx
  obtain ⟨hj,hf,hE,hd⟩ := hx
  have hr := hk _ hj _ hE hd
  refine ⟨(Slow.resizeRows_rip hf hc.le hr).mono le_rfl
    ((Slow.row_shape hf).2.decay (by positivity)),
    (Slow.resizeColumns_rip hf hr).mono le_rfl ?_⟩
  exact le_trans (div_le_div_of_nonneg_right (by linarith only [hc]) (by positivity))
    ((Slow.col_shape hf).2.2.decay (B:=2*C+1) (by positivity))

theorem order_ge_target :
    ∀ᶠ x : ℕ in atTop,
      targetK x ≤ order x ∧ targetK (rows multiplier x) ≤ order x ∧
      targetK x ≤ Slow.order x ∧ targetK (Slow.rows multiplier x) ≤ Slow.order x := by
  have hd : 0 < multiplier := Slope.samplerM₂_pos _
  filter_upwards [eventually_fit hd 0,Slow.eventually_fit hd 0] with x h g
  exact ⟨(row_shape h.2.1).2.sparsity,(col_shape h.2.1).2.2.sparsity,
    (Slow.row_shape g.2.1).2.sparsity,(Slow.col_shape g.2.1).2.2.sparsity⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.TableFamily.preserves
#print axioms ExplicitRIP.RipSize.Algorithm.TableFamily.slow_preserves
#print axioms ExplicitRIP.RipSize.Algorithm.order_ge_target
