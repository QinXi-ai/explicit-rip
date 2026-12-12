import BaseOrder
import RipGramEnergy

/-! # Vanishing of the finite maximum of the actual Gram defects -/

open Filter Topology

namespace ExplicitRIP.RipSize.Algorithm

variable {M n k : ℕ → ℕ} {A : ∀ x, Signs (M x) (n x)} {δ : ℕ → ℝ}

theorem gram_limit (hd : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ x : ℕ in atTop, FlatRIP (normalize (A x)) (k x) (δ x)) :
    Tendsto (fun x ↦ gramDelta (normalize (A x)) (k x)) atTop (𝓝 0) := by
  have hu : Tendsto (fun x ↦ |δ x|) atTop (𝓝 0) := by simpa using hd.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ ↦ gramDelta_nonneg _ _) ?_
  filter_upwards [h] with x hx
  exact (hx.mono le_rfl (le_abs_self _)).gramDelta_le (abs_nonneg _)

def Vanishes (M n k : ℕ → ℕ) (A : ∀ x, Signs (M x) (n x)) :=
  Tendsto (fun x ↦ gramDelta (normalize (A x)) (k x)) atTop (𝓝 0)

/-- This stronger order is the original base sparsity, without rounding
it down to the fixed power quoted in the main theorem. -/
theorem orders_vanish :
    Vanishes id (columns multiplier) order fromRows ∧
    Vanishes (rows multiplier) id order fromColumns ∧
    Vanishes id (Slow.columns multiplier) Slow.order Slow.fromRows ∧
    Vanishes (Slow.rows multiplier) id Slow.order Slow.fromColumns := by
  obtain ⟨C,hC,ht⟩ := generated_tables
  obtain ⟨pr,pc,_,_⟩ := generated_limits hC ht
  obtain ⟨sr,sc,_,_⟩ := Slow.signed_limits base (D:=multiplier) (Slope.samplerM₂_pos _) hC.le ht
  exact ⟨gram_limit (A:=fromRows) (k:=order) pr.decay ((ht.preserves hC).mono fun _ h ↦ h.1),
    gram_limit (A:=fromColumns) (k:=order) pc.decay ((ht.preserves hC).mono fun _ h ↦ h.2),
    gram_limit (A:=Slow.fromRows) (k:=Slow.order) sr.decay
      ((ht.slow_preserves hC).mono fun _ h ↦ h.1),
    gram_limit (A:=Slow.fromColumns) (k:=Slow.order) sc.decay
      ((ht.slow_preserves hC).mono fun _ h ↦ h.2)⟩

theorem Vanishes.mono (h : Vanishes M n k A) {s : ℕ → ℕ}
    (hs : ∀ᶠ x : ℕ in atTop, s x ≤ k x) : Vanishes M n s A := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ gramDelta_nonneg _ _) ?_
  filter_upwards [hs] with x hx
  exact gramDelta_mono _ hx

theorem target_vanishes :
    Vanishes id (columns multiplier) targetK fromRows ∧
    Vanishes (rows multiplier) id (targetK ∘ rows multiplier) fromColumns ∧
    Vanishes id (Slow.columns multiplier) targetK Slow.fromRows ∧
    Vanishes (Slow.rows multiplier) id (targetK ∘ Slow.rows multiplier) Slow.fromColumns := by
  obtain ⟨hr,hc,sr,sc⟩ := orders_vanish
  exact ⟨hr.mono (order_ge_target.mono fun _ hi ↦ hi.1),
    hc.mono (order_ge_target.mono fun _ hi ↦ hi.2.1),
    sr.mono (order_ge_target.mono fun _ hi ↦ hi.2.2.1),
    sc.mono (order_ge_target.mono fun _ hi ↦ hi.2.2.2)⟩

end ExplicitRIP.RipSize.Algorithm

#print axioms ExplicitRIP.RipSize.Algorithm.gram_limit
#print axioms ExplicitRIP.RipSize.Algorithm.orders_vanish
#print axioms ExplicitRIP.RipSize.Algorithm.Vanishes.mono
#print axioms ExplicitRIP.RipSize.Algorithm.target_vanishes
