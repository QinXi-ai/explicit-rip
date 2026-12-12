import SignListLayer

/-!
# Total-list control and extension to arbitrary sublists

The list index is the pair of a matrix and a column. The same array of
signs works for every list and every complex vector.
-/

open Finset Real ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

variable {Y X I : Type}

/-- Partition a large set into pieces of cardinality at most K. -/
lemma sum_chunks (g : Y → ℝ) {C : ℝ} (hC : 0 ≤ C) {K : ℕ} (hK : 0 < K)
    (h : ∀ D : Finset Y, D.card ≤ K → ∑ y ∈ D, g y ≤ C) (D : Finset Y) :
    ∑ y ∈ D, g y ≤ C * (1 + (D.card : ℝ)/K) := by
  classical
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.card ≤ K
    · exact (h D hd).trans (le_mul_of_one_le_right hC
        (le_add_of_nonneg_right (by positivity)))
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (le_of_not_ge hd)
    have hpos : S.Nonempty := card_pos.mp (hs.symm ▸ hK)
    have he := card_sdiff_add_card_eq_card hS
    rw [hs] at he
    have he' : ((D \ S).card : ℝ) + K = D.card := by exact_mod_cast he
    rw [← sum_sdiff hS]
    refine (add_le_add (ih _ (sdiff_ssubset hS hpos)) (h S hs.le)).trans_eq ?_
    rw [← he', add_div, div_self hk.ne']
    ring

def listBound (K : ℕ) := 121 * loss K ^ 2

lemma listBound_nonneg (K : ℕ) : 0 ≤ listBound K := by unfold listBound; positivity

variable [Fintype X] [Nonempty X]

/-- Complex-vector version of the total-list estimate. -/
def TotalList (M : X → Y → ℝ) : Prop :=
  ∀ D : Finset Y, D.card ≤ Fintype.card X → ∀ f : X → ℂ,
    (∑ y ∈ D, ‖∑ x, f x * (M x y : ℂ)‖^2) ≤ listBound (Fintype.card X) * ∑ x, ‖f x‖^2

theorem SignedTests.total {M : X → Y → ℝ}
    (h : SignedTests M (Fintype.card X) (121 * loss (Fintype.card X))) : TotalList M := by
  intro D hD f
  exact (h.complex D hD f).trans_eq (by unfold listBound; ring)

theorem TotalList.arbitrary {M : X → Y → ℝ} (h : TotalList M) (D : Finset Y) (f : X → ℂ) :
    (∑ y ∈ D, ‖∑ x, f x * (M x y : ℂ)‖^2) ≤
      listBound (Fintype.card X) * (1 + (D.card : ℝ)/Fintype.card X) * ∑ x, ‖f x‖^2 := by
  rw [mul_right_comm]
  exact sum_chunks _ (mul_nonneg (listBound_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))
    Fintype.card_pos (fun E hE ↦ h E hE f) D

variable [DecidableEq X]

/-- Analysis operator with the chosen list of output coordinates. -/
def analysisMap (M : X → Y → ℝ) (D : Finset Y) :
    EuclideanSpace ℂ X →L[ℂ] EuclideanSpace ℂ D :=
  (Matrix.toEuclideanLin (Matrix.of fun (y : D) (x : X) ↦ (M x y : ℂ))).toContinuousLinearMap

omit [Nonempty X] in
lemma analysis_norm (M : X → Y → ℝ) (D : Finset Y) (w : EuclideanSpace ℂ X) :
    ‖analysisMap M D w‖^2 = ∑ y ∈ D, ‖∑ x, w x * (M x y : ℂ)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_coe_sort D]
  refine sum_congr rfl fun y _ ↦ ?_
  congr 2
  change (∑ x, (M x y : ℂ) * w x) = _
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [Nonempty X] in
/-- The Gram operator is the sum of the rank-one projectors on
the selected real columns, acting on complex Euclidean space. -/
theorem TotalList.gram {M : X → Y → ℝ} (h : TotalList M)
    (D : Finset Y) (hD : D.card ≤ Fintype.card X) :
    ‖(ContinuousLinearMap.adjoint (analysisMap M D)).comp (analysisMap M D)‖ ≤
      121 * (1 + log (Fintype.card X))^2 := by
  obtain ⟨w,hw,he⟩ := Walsh.norm_attained (analysisMap M D)
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ← sq, he, analysis_norm]
  refine (h D hD (fun x ↦ w x)).trans ?_
  rw [← EuclideanSpace.norm_sq_eq]
  exact mul_le_of_le_one_right (listBound_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)

variable [Fintype I] [DecidableEq I] {W : X → X → ℝ}

theorem FlatOrthogonal.total_list (hW : FlatOrthogonal W)
    (hI : Fintype.card I ≤ Fintype.card X) :
    ∃ σ : I × X → Bool, TotalList (entry W σ) := by
  obtain ⟨σ,hs⟩ := hW.signed_tests hI
  exact ⟨σ,hs.total⟩

end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.TotalList.gram
#print axioms ExplicitRIP.SignList.TotalList.arbitrary
#print axioms ExplicitRIP.SignList.FlatOrthogonal.total_list

