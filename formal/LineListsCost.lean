import LineListsBase

/-!
# List cost at a deletion step

Keep heavy labels attained by R lines, add every offset in U and
take the union over tags. The two independent bounds on kept labels
give the global and local terms in the projection budget.
-/

open Finset

namespace ExplicitRIP.LineLists
noncomputable section

variable {X I C V : Type} [DecidableEq V] {R M n : ℕ}

/-- A retained label is supported by at least R distinct lines. -/
def kept (A : Finset X) (g : X → V) (D : Finset V) (R : ℕ) :=
  D.filter fun z ↦ R ≤ (A.filter fun x ↦ g x = z).card

lemma kept_card (A : Finset X) (g : X → V) (D : Finset V) (hR : 0 < R) :
    (kept A g D R).card ≤ min D.card (A.card / R) := by
  refine le_min (card_filter_le _ _) ((Nat.le_div_iff_mul_le hR).mpr ?_)
  calc
    _ = ∑ _z ∈ kept A g D R, R := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ z ∈ kept A g D R, (A.filter fun x ↦ g x = z).card :=
      sum_le_sum fun _ hz ↦ (mem_filter.mp hz).2
    _ ≤ A.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _

variable [AddCommGroup V] [Fintype I]

/-- Number of entries per color pair after union over all tags. -/
def listCost (I : Type) [Fintype I] (U : AddSubgroup V) [Fintype U] (M R n : ℕ) :=
  Fintype.card I * Fintype.card U * min M (n * Fintype.card U / R)

/-- A single projected list covers all tags and all offsets in U. -/
def aggregate (U : AddSubgroup V) [Fintype U] (A : I → Finset X) (g : X → V)
    (D : I → Finset V) (R : ℕ) :=
  univ.biUnion fun i ↦ (kept (A i) g (D i) R).biUnion fun z ↦
    (univ : Finset U).image fun u : U ↦ z + (u : V)

lemma mem_aggregate {U : AddSubgroup V} [Fintype U] {A : I → Finset X}
    {g : X → V} {D : I → Finset V} {i : I} {z u : V} (hz : z ∈ D i)
    (hcount : R ≤ ((A i).filter fun x ↦ g x = z).card) (hu : u ∈ U) :
    z + u ∈ aggregate U A g D R := by
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨hz,hcount⟩,
    mem_image.mpr ⟨⟨u,hu⟩,mem_univ _,rfl⟩⟩⟩

theorem aggregate_card (U : AddSubgroup V) [Fintype U] (A : I → Finset X) (g : X → V)
    (D : I → Finset V) (hD : ∀ i, (D i).card ≤ M) (hR : 0 < R)
    (hA : ∀ i, (A i).card ≤ n * Fintype.card U) :
    (aggregate U A g D R).card ≤ listCost I U M R n := by
  unfold aggregate listCost
  rw [mul_assoc, mul_comm (Fintype.card U), ← card_univ (α := I)]
  apply card_biUnion_le_card_mul
  intro i _
  have hk := (kept_card (A i) g (D i) hR).trans
    (min_le_min (hD i) (Nat.div_le_div_right (hA i)))
  refine le_trans ?_ (Nat.mul_le_mul_right (Fintype.card U) hk)
  exact card_biUnion_le_card_mul _ _ _ (fun z _ ↦ card_image_le.trans_eq card_univ)

/-- Total cost of all the lists in one application of the projection estimate. -/
def Fits (C I : Type) [Fintype C] [Fintype I] (U : AddSubgroup V) [Fintype U]
    (M R : ℕ) (budget : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, (↑(Fintype.card C * listCost I U M R n) : ℝ) ≤ budget n

omit [DecidableEq V] in
/-- It suffices to check the global heavy-label bound and a local
coefficient involving the square of the coset size. -/
theorem Fits.of_bounds [Fintype C] {U : AddSubgroup V} [Fintype U] {Q δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ)
    (hglobal : (↑(Fintype.card C * Fintype.card I * Fintype.card U * M) : ℝ) ≤ Q * δ)
    (hlocal : (↑(Fintype.card C * Fintype.card I * Fintype.card U * Fintype.card U) : ℝ) ≤
      (R : ℝ) * δ) : Fits C I U M R (fun n ↦ min Q (n : ℝ) * δ) := by
  intro n
  dsimp only
  let A := Fintype.card C * Fintype.card I * Fintype.card U
  let k := min M (n * Fintype.card U / R)
  have he : Fintype.card C * listCost I U M R n = A * k := by
    unfold listCost A k
    simp only [mul_assoc]
  rw [he, min_mul_of_nonneg _ _ hδ]
  refine le_min ((Nat.cast_le.mpr (Nat.mul_le_mul_left A (min_le_left _ _))).trans hglobal) ?_
  have hk : k * R ≤ n * Fintype.card U :=
    (Nat.le_div_iff_mul_le hR).mp (min_le_right _ _)
  have hnat : A*k*R ≤ n * (A*Fintype.card U) := by
    rw [mul_assoc, mul_left_comm n A]
    exact Nat.mul_le_mul_left _ hk
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hR : 0 < (R : ℝ))
  rw [← Nat.cast_mul]
  refine (Nat.cast_le.mpr hnat).trans ?_
  rw [Nat.cast_mul, mul_assoc (n : ℝ), mul_comm δ]
  exact mul_le_mul_of_nonneg_left hlocal (Nat.cast_nonneg _)

end
end ExplicitRIP.LineLists

#print axioms ExplicitRIP.LineLists.aggregate_card
#print axioms ExplicitRIP.LineLists.Fits.of_bounds

