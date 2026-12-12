import RipBase

/-! # Deleting columns, permuting rows and weakening a flat RIP estimate -/

open Finset

namespace ExplicitRIP.FlatRIP
noncomputable section

variable {M N P Q : Type} [Fintype M] [Fintype N] [Fintype P] [Fintype Q]
  {Ψ : M → N → ℂ} {k k' : ℕ} {δ δ' : ℝ}

theorem mono (h : FlatRIP Ψ k δ) (hk : k' ≤ k) (hδ : δ ≤ δ') :
    FlatRIP Ψ k' δ' := by
  refine ⟨h.flat, fun I hI x hx ↦ (h.bounds I (hI.trans hk) x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hδ (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem reindex_rows (h : FlatRIP Ψ k δ) (e : P ≃ M) :
    FlatRIP (fun r i ↦ Ψ (e r) i) k δ := by
  constructor
  · intro r i
    rw [Fintype.card_congr e]
    exact h.flat _ _
  · intro I hI x hx
    rw [e.sum_comp (fun r ↦ ‖∑ i, Ψ r i * x i‖^2)]
    exact h.bounds I hI x hx

/-- Restriction along an arbitrary column embedding, by zero extension. -/
theorem restrict (h : FlatRIP Ψ k δ) (e : Q ↪ N) :
    FlatRIP (fun r i ↦ Ψ r (e i)) k δ := by
  refine ⟨fun r i ↦ h.flat r (e i), ?_⟩
  intro I hI x hx
  let y := Function.extend e x (fun _ ↦ 0)
  have hy (i : Q) : y (e i) = x i := e.injective.extend_apply _ _ _
  have hz (i : N) (hi : i ∉ Set.range e) : y i = 0 := Function.extend_apply' _ _ _ hi
  have hI' : (I.map e).card ≤ k := by rwa [card_map]
  have hy' (i : N) (hi : i ∉ I.map e) : y i = 0 := by
    by_cases hi' : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi'
      rw [hy]
      exact hx j (fun hj ↦ hi (mem_map.mpr ⟨j,hj,rfl⟩))
    · exact hz i hi'
  have hr (r : M) : ∑ i, Ψ r (e i) * x i = ∑ i, Ψ r i * y i := by
    exact Fintype.sum_of_injective e e.injective _ _ (fun i hi ↦ by rw [hz i hi, mul_zero])
      (fun i ↦ by rw [hy])
  have hw : ∑ i, ‖x i‖^2 = ∑ i, ‖y i‖^2 :=
    Fintype.sum_of_injective e e.injective _ _ (fun i hi ↦ by simp [hz i hi])
      (fun i ↦ by rw [hy])
  simp_rw [hr, hw]
  exact h.bounds _ hI' y hy'

/-- Convert to the requested finite dimensions, keeping any subset of columns. -/
theorem to_fin (h : FlatRIP Ψ k δ) {m n : ℕ} (hm : Fintype.card M = m)
    (hn : n ≤ Fintype.card N) : ∃ A : Fin m → Fin n → ℂ, FlatRIP A k δ := by
  let e : Fin m ≃ M := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hm])
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin n) (β := N) (by rwa [Fintype.card_fin])
  exact ⟨_, (h.reindex_rows e).restrict f⟩

end
end ExplicitRIP.FlatRIP

#print axioms ExplicitRIP.FlatRIP.restrict
#print axioms ExplicitRIP.FlatRIP.to_fin
