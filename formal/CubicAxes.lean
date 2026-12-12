import CubicBase

/-! # Low directions in dimension three

A proper span lies in the kernel of a nonzero functional. Otherwise it
contains a basis, which is reordered to put a minimum-weight axis first.
-/

namespace ExplicitRIP.Cubic
noncomputable section

variable {E : Type} [Field E]

/-- Select three spanning directions, or place all directions in a plane. -/
theorem axes_or_plane (D : Finset (Fin 3 → E)) (w : (Fin 3 → E) → ℕ) :
    (∃ H : Submodule E (Fin 3 → E), Module.finrank E H = 2 ∧ ∀ x ∈ D, x ∈ H) ∨
    ∃ b : Module.Basis (Fin 3) E (Fin 3 → E),
      (∀ i, b i ∈ D) ∧ w (b 0) ≤ w (b 1) ∧ w (b 0) ≤ w (b 2) := by
  rcases eq_or_lt_of_le (le_top : Submodule.span E (D : Set (Fin 3 → E)) ≤ ⊤) with ht | ht
  · right
    obtain ⟨T, hT, hspan, hli⟩ := exists_linearIndependent E (D : Set (Fin 3 → E))
    let := (D.finite_toSet.subset hT).fintype
    have htop : ⊤ ≤ Submodule.span E (Set.range (Subtype.val : T → Fin 3 → E)) := by
      rw [Subtype.range_coe, hspan, ht]
    let b := Module.Basis.mk hli htop
    have hcard : Fintype.card T = 3 := by
      rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
    let b' := b.reindex (Fintype.equivFinOfCardEq hcard)
    have hmem (i : Fin 3) : b' i ∈ D := by
      simp only [b', b, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact hT (Subtype.property _)
    obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image (fun j ↦ w (b' j)) Finset.univ_nonempty
    let B := b'.reindex (Equiv.swap 0 i)
    have hfirst (j : Fin 3) : w (B 0) ≤ w (B j) := by
      simp only [B, Module.Basis.reindex_apply b', Equiv.symm_swap, Equiv.swap_apply_left]
      exact hmin _ (Finset.mem_univ _)
    refine ⟨B, fun j ↦ ?_, hfirst 1, hfirst 2⟩
    simp only [B, Module.Basis.reindex_apply b']
    exact hmem _
  · left
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ ht
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [Module.finrank_pi, Fintype.card_fin] at hk
    exact ⟨LinearMap.ker f, by omega, fun x hx ↦ hle (Submodule.subset_span hx)⟩

/-- A basis used as the three rows has nonzero determinant. -/
theorem det_axes_ne (b : Module.Basis (Fin 3) E (Fin 3 → E)) :
    (Matrix.of ![b 0, b 1, b 2]).det ≠ 0 := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_row_iff, Matrix.row_of]
  have hb : ![b 0, b 1, b 2] = (b : Fin 3 → Fin 3 → E) := by
    funext i
    fin_cases i <;> rfl
  rw [hb]
  exact b.linearIndependent

/-- Three directions in the same two-dimensional plane have zero determinant. -/
theorem det_plane_zero (H : Submodule E (Fin 3 → E)) (hH : Module.finrank E H = 2)
    (x y z : Fin 3 → E) (hx : x ∈ H) (hy : y ∈ H) (hz : z ∈ H) :
    (Matrix.of ![x, y, z]).det = 0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  rw [Matrix.row_of]
  intro hli
  have hle : Submodule.span E (Set.range ![x, y, z]) ≤ H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have h := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin, hH] at h
  omega

end
end ExplicitRIP.Cubic

#print axioms ExplicitRIP.Cubic.axes_or_plane
#print axioms ExplicitRIP.Cubic.det_axes_ne
#print axioms ExplicitRIP.Cubic.det_plane_zero
