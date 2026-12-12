import SlopeGridMass

/-!
# A slope step followed by deletion of heavy output atoms

The retained weights live on the original sample space. This allows
all later prefix estimates to use the same reference weights.
-/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ μ₀ : Ω → ℝ} {N : ℕ} {τ : ℝ}

/-- Uniform list control bounds the cost of deleting all atoms strictly
above the threshold. The retained weights are never renormalized. -/
theorem delete_heavy {T : Type} [Fintype T] [DecidableEq T] (f : Ω → T)
    (hμ : ∀ x, 0 ≤ μ x) (htotal : ∑ x, μ x ≤ 1) (hτ : 0 < τ) (hNτ : 1 ≤ (N : ℝ)*τ)
    {cost : ℝ} (hlists : ∀ L : Finset T, L.card ≤ N → (∑ x with f x ∈ L, μ x) ≤ cost) :
    ∃ ν : Ω → ℝ, (∀ x, 0 ≤ ν x) ∧ (∀ x, ν x ≤ μ x) ∧
      (∑ x, (μ x - ν x)) ≤ cost ∧ ∀ t, (∑ x with f x = t, ν x) ≤ τ := by
  let L := univ.filter fun t ↦ τ < ∑ x with f x = t, μ x
  have hL : L.card ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_of_mul_le_mul_right _ hτ
    calc
      (L.card : ℝ)*τ = ∑ _t ∈ L, τ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ L, ∑ x with f x = t, μ x :=
        sum_le_sum fun t ht ↦ (mem_filter.mp ht).2.le
      _ = ∑ x with f x ∈ L, μ x := sum_fiberwise_eq_sum_filter univ L f μ
      _ ≤ ∑ x, μ x := sum_le_univ_sum_of_nonneg hμ
      _ ≤ (N : ℝ)*τ := htotal.trans hNτ
  let ν (x : Ω) := if f x ∈ L then 0 else μ x
  have hν (x) : ν x ≤ μ x := by
    unfold ν
    split
    · exact hμ x
    · exact le_rfl
  refine ⟨ν, ?_, hν, ?_, ?_⟩
  · intro x
    unfold ν
    split
    · exact le_rfl
    · exact hμ x
  · refine le_trans ?_ (hlists L hL)
    rw [sum_filter]
    refine sum_le_sum fun x _ ↦ ?_
    unfold ν
    split <;> simp
  · intro t
    by_cases ht : t ∈ L
    · refine le_trans (le_of_eq (sum_eq_zero fun x hx ↦ ?_)) hτ.le
      exact ite_eq_left ((mem_filter.mp hx).2.symm ▸ ht)
    refine (sum_le_sum fun x _ ↦ hν x).trans (le_of_not_gt fun h ↦ ?_)
    exact ht (mem_filter.mpr ⟨mem_univ _, h⟩)

variable {F I J : Type} [Field F] [DecidableEq F] [Fintype F] [DecidableEq I] [DecidableEq J]
variable {P : Ω → I} {Q : Ω → J} {X : Ω → F × F} {u v : Ω → F} {U V : Finset F}
variable {a b c W : ℝ}

/-- One step of the dependent-block slope sampler. The first term is
the cost of the exceptional points, and the last two come from short
lists of numerator and denominator shifts, respectively. -/
theorem weakcenter_delete (hfour : FourLists F N W) (hW : 1 ≤ W)
    (hμ : ∀ x, 0 ≤ μ x) (hle : ∀ x, μ x ≤ μ₀ x) (htotal : ∑ x, μ₀ x ≤ 1)
    (hu : ∀ x, u x ∈ U) (hv : ∀ x, v x ∈ V)
    (hX : ∀ x y, P x = P y → X x = X y)
    (hQu : ∀ x y, Q x = Q y → P x = P y ∧ u x = u y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : ∀ i t, (∑ x with P x = i ∧ u x = t, μ x) ≤ a * ∑ x with P x = i, μ₀ x)
    (hQ : ∀ i t, (∑ x with Q x = i ∧ v x = t, μ x) ≤ b * ∑ x with Q x = i, μ₀ x)
    (hpoint : ∀ p, (∑ x with X x = p, μ x) ≤ c)
    (hτ : 0 < τ) (hNτ : 1 ≤ (N : ℝ)*τ) :
    ∃ ν : Ω → ℝ, (∀ x, 0 ≤ ν x) ∧ (∀ x, ν x ≤ μ x) ∧
      (∑ x, (μ x - ν x)) ≤
        (U.card : ℝ)^3 * (V.card : ℝ)^2 * ((N : ℝ)^2/W + N) * c +
          (2*(V.card : ℝ)+1)*a + 2*b ∧
      ∀ t, (∑ x with slope (X x) (u x) (v x) = t, ν x) ≤ τ := by
  have hsub := (sum_le_sum (s := univ) fun x _ ↦ hle x).trans htotal
  refine delete_heavy (fun x ↦ slope (X x) (u x) (v x)) hμ hsub hτ hNτ fun L hL ↦ ?_
  exact weakcenter hfour hW hμ hle htotal hu hv hX hQu ha hb hc hP hQ hpoint
    (fun _ _ ↦ L) (fun _ _ _ _ ↦ hL)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.delete_heavy
#print axioms ExplicitRIP.Slope.weakcenter_delete

