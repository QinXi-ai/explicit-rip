import SlopeGridCover

/-!
# Mass of a hit for dependent blocks

Only subprobability weights and the two joint mass inequalities relative
to the original prefixes are needed. There is no division by prefix mass,
including on prefixes with zero weight.
-/

open Finset

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω I J : Type} [Fintype Ω] [DecidableEq I] [DecidableEq J]
variable {μ μ₀ : Ω → ℝ} {P : Ω → I} {Q : Ω → J}

/-- A list fixed on each prefix fiber can be charged to the reference
mass of that fiber, even if the weights have undergone further deletions. -/
theorem prefix_list_bound {T : Type} [DecidableEq T] {u : Ω → T} {a : ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ₀ x) (htotal : ∑ x, μ₀ x ≤ 1) (ha : 0 ≤ a)
    (hP : ∀ i t, (∑ x with P x = i ∧ u x = t, μ x) ≤ a * ∑ x with P x = i, μ₀ x)
    (L : Ω → Finset T) (hL : ∀ x y, P x = P y → L x = L y)
    {M : ℕ} (hM : ∀ x, (L x).card ≤ M) :
    (∑ x with u x ∈ L x, μ x) ≤ (M : ℝ)*a := by
  let R := univ.image P
  have him (x : Ω) : P x ∈ R := mem_image_of_mem P (mem_univ x)
  have h₁ : ∀ x ∈ univ.filter (fun x ↦ u x ∈ L x), P x ∈ R := fun x _ ↦ him x
  have h₂ : ∀ x ∈ univ, P x ∈ R := fun x _ ↦ him x
  refine le_trans ?_ (show (M : ℝ)*a * (∑ x, μ₀ x) ≤ (M : ℝ)*a by
    simpa using mul_le_mul_of_nonneg_left htotal (show 0 ≤ (M : ℝ)*a by positivity))
  rw [← sum_fiberwise_of_maps_to h₁ μ, ← sum_fiberwise_of_maps_to h₂ μ₀, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨w, _, rfl⟩ := mem_image.mp hi
  have he : (univ.filter (fun x ↦ u x ∈ L x)).filter (fun x ↦ P x = P w) =
      (univ.filter (fun x ↦ P x = P w)).filter (fun x ↦ u x ∈ L w) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hx⟩
      exact ⟨hx, hL x w hx ▸ hu⟩
    · rintro ⟨hx, hu⟩
      exact ⟨(hL x w hx).symm ▸ hu, hx⟩
  rw [he, ← sum_fiberwise_eq_sum_filter _ (L w) u μ]
  simp only [filter_filter]
  refine (sum_le_sum fun t _ ↦ hP (P w) t).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  have hm := sum_nonneg (s := univ.filter fun x ↦ P x = P w) (fun x _ ↦ hμ₀ x)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM w)) (mul_nonneg ha hm)

private lemma mass_cover_three (hμ : ∀ x, 0 ≤ μ x) (H A B C : Ω → Prop)
    [DecidablePred H] [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (h : ∀ x, H x → A x ∨ B x ∨ C x) :
    (∑ x with H x, μ x) ≤ (∑ x with A x, μ x) + (∑ x with B x, μ x) +
      (∑ x with C x, μ x) := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  have hn (D : Prop) [Decidable D] : 0 ≤ (if D then μ x else 0) := by
    split
    · exact hμ x
    · exact le_rfl
  by_cases hh : H x
  · rw [ite_eq_left hh]
    rcases h x hh with ha | hb | hc
    · rw [ite_eq_left ha]
      exact (le_add_of_nonneg_right (hn (B x))).trans (le_add_of_nonneg_right (hn (C x)))
    · rw [ite_eq_left hb]
      exact (le_add_of_nonneg_left (hn (A x))).trans (le_add_of_nonneg_right (hn (C x)))
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_left (add_nonneg (hn (A x)) (hn (B x)))
  rw [ite_eq_right hh]
  exact add_nonneg (add_nonneg (hn (A x)) (hn (B x))) (hn (C x))

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]
variable {X : Ω → F × F} {u v : Ω → F} {U V : Finset F} {a b c W : ℝ} {N : ℕ}

/-- Hit mass for arbitrary lists depending on both shifts. -/
theorem weakcenter (hfour : FourLists F N W) (hW : 1 ≤ W)
    (hμ : ∀ x, 0 ≤ μ x) (hle : ∀ x, μ x ≤ μ₀ x) (htotal : ∑ x, μ₀ x ≤ 1)
    (hu : ∀ x, u x ∈ U) (hv : ∀ x, v x ∈ V)
    (hX : ∀ x y, P x = P y → X x = X y)
    (hQu : ∀ x y, Q x = Q y → P x = P y ∧ u x = u y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : ∀ i t, (∑ x with P x = i ∧ u x = t, μ x) ≤ a * ∑ x with P x = i, μ₀ x)
    (hQ : ∀ i t, (∑ x with Q x = i ∧ v x = t, μ x) ≤ b * ∑ x with Q x = i, μ₀ x)
    (hpoint : ∀ p, (∑ x with X x = p, μ x) ≤ c)
    (D : F → F → Finset F) (hD : ∀ s ∈ U, ∀ t ∈ V, (D s t).card ≤ N) :
    (∑ x with slope (X x) (u x) (v x) ∈ D (u x) (v x), μ x) ≤
      (U.card : ℝ)^3 * (V.card : ℝ)^2 * ((N : ℝ)^2/W + N) * c +
        (2*(V.card : ℝ)+1)*a + 2*b := by
  have hμ₀ (x) := (hμ x).trans (hle x)
  have hE : (∑ x with X x ∈ exceptional U V D, μ x) ≤
      (U.card : ℝ)^3 * (V.card : ℝ)^2 * ((N : ℝ)^2/W + N) * c := by
    rw [← sum_fiberwise_eq_sum_filter univ (exceptional U V D) X μ]
    refine (sum_le_sum fun p _ ↦ hpoint p).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (exceptional_card hfour hW U V D hD) hc
  have hU := prefix_list_bound hμ₀ htotal ha hP (fun x ↦ allowU U V D (X x))
    (fun x y h ↦ congrArg (allowU U V D) (hX x y h)) (fun x ↦ allowU_card U V D (X x))
  have hV := prefix_list_bound hμ₀ htotal hb hQ (fun x ↦ allowV V D (X x) (u x))
    (fun x y h ↦ by rw [hX x y (hQu x y h).1, (hQu x y h).2])
    (fun x ↦ allowV_card V D (X x) (u x))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hU hV
  exact (mass_cover_three hμ _ (fun x ↦ X x ∈ exceptional U V D)
    (fun x ↦ u x ∈ allowU U V D (X x)) (fun x ↦ v x ∈ allowV V D (X x) (u x))
    (fun x h ↦ hit_cover (hu x) (hv x) h)).trans (add_le_add (add_le_add hE hU) hV)

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.prefix_list_bound
#print axioms ExplicitRIP.Slope.weakcenter

