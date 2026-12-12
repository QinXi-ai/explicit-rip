import RipStatement
import ProblemNine

/-! # The four programs meet the standalone specification

The definitions being certified are the Boolean reference algorithms.
The bit complexity of evaluating them is proved in the manuscript.
-/

open Filter Finset Real Topology
open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open scoped Classical

namespace ExplicitRIP.Statement

theorem delta_eq {m n : ℕ} (s : Signs m n) (k : ℕ) :
    delta (matrix s) k = gramDelta (normalize s) k := rfl

private theorem certify {M N K : ℕ → ℕ} {s : ∀ x, Signs (M x) (N x)}
    {L : ℝ → ℝ} {C : ℝ} (hc : 0 < C) (h : Asymptotics M N K s)
    (hn : Tendsto N atTop atTop)
    (hl : Tendsto (fun x ↦ L (M x:ℝ)) atTop atTop)
    (hs : ∀ᶠ x : ℕ in atTop, C * (L (M x:ℝ))^(-1/224:ℝ) ≤ 1/2)
    (hr : ∀ᶠ x : ℕ in atTop, (L (M x:ℝ))^(1/16:ℝ) / 2^32 ≤ (N x:ℝ) / M x ∧
      (N x:ℝ) / M x ≤ 2 * (L (M x:ℝ))^(1/16:ℝ))
    (hb : ∀ᶠ x : ℕ in atTop,
      FlatRIP (normalize (s x)) (K x) (C * (L (M x:ℝ))^(-1/224:ℝ))) :
    Guarantee L C M N K s := by
  refine ⟨h.diverges,hn,h.ratio,h.rip,h.exponent,h.below,h.above,
    fun x ↦ approximate_error (s x),?_⟩
  filter_upwards [hr,hb,hs,hl.eventually (eventually_ge_atTop 0),
    h.diverges.eventually (eventually_gt_atTop 0)] with x r b a l p
  have he := b.gramDelta_le (by positivity)
  exact ⟨r.1,r.2,he,he.trans a,b.unit_columns p,sparse_energy_of_gramDelta_le le_rfl⟩

/-- Every row count used with prescribed columns is a power of four. -/
theorem four_power (j E n : ℕ) : ∃ w : ℕ,
    (2:ℕ)^(rowBits j E + colTensor j E n + 2*j) = 4^w := by
  let w := 480050*E + 40*j*batch j + 245*j + (Nat.clog 2 n - colBits j E + 1)/2 + j
  have he : rowBits j E + colTensor j E n + 2*j = 2*w := by
    unfold w rowBits colTensor
    ring
  exact ⟨w, by rw [he, pow_mul, show (2:ℕ)^2 = 4 by decide]⟩

private theorem dyadic_of_four {M : ℕ → ℕ} (s : ∀ n, Signs (M n) n)
    (h : ∀ n, ∃ w : ℕ, M n = 4^w) : Dyadic M s := by
  intro n
  obtain ⟨w,hw⟩ := h n
  have hp : √(M n:ℝ) = (2:ℝ)^w := by
    rw [hw, Nat.cast_pow, show ((4:ℕ):ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2,
      pow_mul, Real.sqrt_sq (by positivity)]
  exact ⟨w,hw,fun i j ↦ by simp [matrix,hp]⟩

/-- A single constant and no advice. For both choices of L, the first
program takes the number of rows, the second takes the number of columns.
See RipStatement.lean for the complete statement using only Mathlib. -/
theorem answer :
    (2/3:ℝ) < 640077/960100 ∧
    Dyadic (Algorithm.rows multiplier) fromColumns ∧
    Dyadic (Slow.rows multiplier) Slow.fromColumns ∧
    ∃ C : ℝ, 0 < C ∧
      Guarantee log C id (columns multiplier) order fromRows ∧
      Guarantee log C (Algorithm.rows multiplier) id order fromColumns ∧
      Guarantee (log ∘ log) C id (Slow.columns multiplier) Slow.order Slow.fromRows ∧
      Guarantee (log ∘ log) C (Slow.rows multiplier) id Slow.order Slow.fromColumns := by
  obtain ⟨hg,h₁,h₂,h₃,h₄⟩ := problem_nine
  obtain ⟨c,hc,ht⟩ := generated_tables
  obtain ⟨r,k,hr,hk⟩ := generated_limits hc ht
  obtain ⟨u,v,hu,hv⟩ := Slow.signed_limits base (D:=multiplier) (Slope.samplerM₂_pos _) hc.le ht
  have hC : 0 < 8*(2*c+1) := by positivity
  have hb := ht.preserves hc
  have hs := ht.slow_preserves hc
  refine ⟨hg,dyadic_of_four _ (fun n ↦ four_power (level n) (exponent multiplier n) n),
    dyadic_of_four _ (fun n ↦ four_power (Slow.level n) (Slow.exponent multiplier n) n),_,
    hC,certify hC h₁ r.columns (log_rows r.rows) r.small ?_ (hb.mono fun _ h ↦ h.1),
    certify hC h₂ k.columns (log_rows k.rows) k.small ?_ (hb.mono fun _ h ↦ h.2),
    certify hC h₃ u.columns (Slow.loglog_rows u.rows) u.small ?_ (hs.mono fun _ h ↦ h.1),
    certify hC h₄ v.columns (Slow.loglog_rows v.rows) v.small ?_ (hs.mono fun _ h ↦ h.2)⟩
  · exact hr.mono fun _ h ↦ ⟨h.proven.1.lower,h.proven.1.upper⟩
  · exact hk.mono fun _ h ↦ ⟨h.2.proven.1.lower,h.2.proven.1.upper⟩
  · exact hu.mono fun _ h ↦ ⟨h.proven.1.lower,h.proven.1.upper⟩
  · exact hv.mono fun _ h ↦ ⟨h.2.proven.1.lower,h.2.proven.1.upper⟩

end ExplicitRIP.Statement

#print axioms ExplicitRIP.Statement.delta_eq
#print axioms ExplicitRIP.Statement.four_power
#print axioms ExplicitRIP.Statement.answer
