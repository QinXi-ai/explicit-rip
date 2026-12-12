import SlopeDelete

/-! # A family of functions with bounded atoms after deletions -/

open Finset

namespace ExplicitRIP.Slope
noncomputable section


variable {Ω I J P X Y : Type} [Fintype Ω] [Fintype I] [Fintype J]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq P]

/-- For each input law there is a separate subprobability at every
seed pair. The cost is a sum over the seeds, without normalization. -/
def Smooth (Z : I → J → Ω → X) (u v L : ℝ) : Prop :=
  ∀ μ : Ω → ℝ, (∀ x, 0 ≤ μ x) → (∑ x, μ x) ≤ 1 → (∀ x, μ x ≤ u) →
  ∃ ξ : I → J → Ω → ℝ, (∀ i j x, 0 ≤ ξ i j x) ∧ (∀ i j x, ξ i j x ≤ μ x) ∧
    (∑ i, ∑ j, ∑ x, (μ x - ξ i j x)) ≤ L ∧
    ∀ i j t, fiberMass (ξ i j) (Z i j) t ≤ v

theorem Smooth.mono {Z : I → J → Ω → X} {u u' v v' L L' : ℝ} (h : Smooth Z u v L)
    (hu : u' ≤ u) (hv : v ≤ v') (hl : L ≤ L') : Smooth Z u' v' L' := by
  intro μ hn hs hm
  obtain ⟨ξ,hξ,hle,hcost,hcap⟩ := h μ hn hs (fun x ↦ (hm x).trans hu)
  exact ⟨ξ,hξ,hle,hcost.trans hl,fun i j t ↦ (hcap i j t).trans hv⟩

/-- The first reduction of entropy, with the second seed still unused. -/
theorem smooth_base [Fintype X] [DecidableEq I] [DecidableEq Ω]
    {a : ℕ} (E : I → Ω → X) (hE : Recovers E a)
    {c τ : ℝ} (hc : 0 ≤ c) (hτ : 0 < τ) :
    Smooth (fun i (_ : J) ↦ E i) c τ
      ((Fintype.card J : ℝ) * evalCost I Unit a c τ) := by
  intro μ hn hs hm
  let p : Ω → Unit := fun _ ↦ ()
  have hμ (x : Ω) : fiberMass μ id x ≤ c := by
    unfold fiberMass
    have h : univ.filter (fun y ↦ id y = x) = {x} := by ext; simp
    rw [h, sum_singleton]
    exact hm x
  obtain ⟨ν,hν,hle,hcost,hcap⟩ := prepare_prefixes (R := Unit)
    (A := fun _ ↦ Unit) (B := fun _ ↦ Ω) (U := fun _ ↦ X)
    μ hn hs (fun _ ↦ p) (fun _ ↦ id) (fun _ ↦ E)
    (a := fun _ ↦ a) (c := fun _ ↦ c) (τ := fun _ ↦ τ)
    (fun _ ↦ hE) (fun _ ↦ hc) (fun _ ↦ hτ) (fun _ ↦ hμ)
  refine ⟨fun i _ ↦ ν i, fun i _ ↦ hν i, fun i _ ↦ hle i, ?_, ?_⟩
  · rw [sum_comm]
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := (univ : Finset J)) (fun _ _ ↦
        show ∑ i, ∑ x, (μ x - ν i x) ≤ evalCost I Unit a c τ from by simpa using hcost))
  · intro i _ t
    have h := hcap i (ν i) (fun _ ↦ le_rfl) () () t
    simp [jointMass, fiberMass, p] at h
    exact h.trans (mul_le_of_le_one_right hτ.le hs)

theorem fiber_injection {μ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    {g : Ω → X} (hx : ∀ t, fiberMass μ g t ≤ c)
    (f : X → Y) (hf : Function.Injective f) (t : Y) :
    fiberMass μ (f ∘ g) t ≤ c := by
  by_cases ht : ∃ x, f x = t
  · obtain ⟨x, rfl⟩ := ht
    simpa only [fiberMass, Function.comp_apply, hf.eq_iff] using hx x
  have hz : fiberMass μ (f ∘ g) t = 0 := by
    refine sum_eq_zero fun x h ↦ ?_
    exact (ht ⟨g x, (mem_filter.mp h).2⟩).elim
  exact hz.trans_le hc

theorem joint_injection {μ μ₀ : Ω → ℝ} (h₀ : ∀ x, 0 ≤ μ₀ x) {a : ℝ} (ha : 0 ≤ a)
    {p : Ω → P} {g : Ω → X}
    (h : ∀ z t, jointMass μ p g z t ≤ a * fiberMass μ₀ p z)
    (f : X → Y) (hf : Function.Injective f) (z : P) (t : Y) :
    jointMass μ p (f ∘ g) z t ≤ a * fiberMass μ₀ p z := by
  by_cases ht : ∃ x, f x = t
  · obtain ⟨x, rfl⟩ := ht
    simpa only [jointMass, Function.comp_apply, hf.eq_iff] using h z x
  have hz : jointMass μ p (f ∘ g) z t = 0 := by
    refine sum_eq_zero fun x h ↦ ?_
    exact (ht ⟨g x, (mem_filter.mp h).2.2⟩).elim
  exact hz.trans_le (mul_nonneg ha (fiber_nonneg h₀ _ _))

/-- The input alphabet and the size used by the slope tables. -/
def atom (r : ℝ) (m : ℕ) : ℝ := (2 : ℝ)^(-r * m)

lemma atom_pos (r : ℝ) (m : ℕ) : 0 < atom r m := Real.rpow_pos_of_pos (by norm_num) _

/-- Uniform information about the retained signal and its determining
prefix. A different μ-dependent witness is permitted in Smooth, while
the functions and their history are fixed independently of μ. -/
def HasStage (Ω I J : Type) [Fintype Ω] [Fintype I] [Fintype J]
    (m s : ℕ) (u r L : ℝ) : Prop :=
  ∃ (P X : Type) (_ : Fintype P) (_ : Fintype X) (_ : DecidableEq X),
    Fintype.card P ≤ 2^s ∧ Fintype.card X = 2^m ∧
    ∃ (p : I → Ω → P) (Z : I → J → Ω → X),
      (∀ i j x y, p i x = p i y → Z i j x = Z i j y) ∧
      Smooth Z u (atom r m) L

/-- The count of surviving probability outside an arbitrary list is
independent of the witnesses of smoothness. -/
theorem smooth_lists [Fintype X] {Z : I → J → Ω → X} {u v L B : ℝ}
    (h : Smooth Z u v L) (hv : 0 ≤ v) (μ : Ω → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (hs : ∑ x, μ x ≤ 1) (hm : ∀ x, μ x ≤ u)
    (D : I → J → Finset X) (hD : ∀ i j, ((D i j).card : ℝ) ≤ B) :
    (∑ i, ∑ j, ∑ x with Z i j x ∈ D i j, μ x) ≤
      L + (Fintype.card I : ℝ) * Fintype.card J * B * v := by
  obtain ⟨ξ,hξ,hle,hcost,hcap⟩ := h μ hn hs hm
  have ht (i : I) (j : J) : ∑ x with Z i j x ∈ D i j, μ x ≤
      (∑ x, (μ x - ξ i j x)) + B * v := by
    calc
      _ = (∑ x with Z i j x ∈ D i j, (μ x - ξ i j x)) +
          ∑ x with Z i j x ∈ D i j, ξ i j x := by rw [sum_sub_distrib, sub_add_cancel]
      _ ≤ _ := by
        refine add_le_add (sum_le_univ_sum_of_nonneg (fun x ↦ sub_nonneg.mpr (hle i j x))) ?_
        rw [weighted_fiber (ξ i j) (Z i j) (fun t ↦ t ∈ D i j)]
        refine (sum_le_sum fun t _ ↦ hcap i j t).trans ?_
        rw [sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
        exact mul_le_mul_of_nonneg_right (hD i j) hv
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ht i j).trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  exact add_le_add hcost (le_of_eq (by ring))

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.smooth_base
#print axioms ExplicitRIP.Slope.smooth_lists
