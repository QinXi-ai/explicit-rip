import SignListColumnsEnergy

/-! # From per-class atom bounds to the flat RIP statement for the actual columns -/

open Finset ExplicitRIP.Assembly ExplicitRIP.SignTest

namespace ExplicitRIP.SignList
noncomputable section

section Indexing

variable {K X L Z J : Type}

/-- Every class can use its own set of up to k atoms, with all frame
coordinates available at a selected atom. -/
def SmallClasses (k : ℕ) (f : K → X → L → Z → J → ℂ) : Prop :=
  ∀ a s τ, ∃ A : Finset Z, A.card ≤ k ∧ ∀ x ∉ A, f a s τ x = 0

def unpack (v : K × X × L × Z × J → ℂ) (a : K) (s : X) (τ : L) (x : Z) (j : J) :=
  v (a,s,τ,x,j)

theorem unpack_small {k : ℕ} {v : K × X × L × Z × J → ℂ}
    {A : Finset (K × X × L × Z × J)} (hA : A.card ≤ k) (hv : ∀ i ∉ A, v i = 0) :
    SmallClasses k (unpack v) := by
  classical
  intro a s τ
  refine ⟨A.image (fun i ↦ i.2.2.2.1), card_image_le.trans hA, ?_⟩
  intro x hx
  funext j
  exact hv (a,s,τ,x,j) (fun h ↦ hx (mem_image_of_mem _ h))

theorem unpack_energy [Fintype K] [Fintype X] [Fintype L] [Fintype Z] [Fintype J]
    (v : K × X × L × Z × J → ℂ) :
    (∑ i, ‖v i‖^2) = ∑ a, ∑ s, ∑ τ, ∑ x, en (unpack v a s τ x) := by
  simp only [Fintype.sum_prod_type,unpack,en]

end Indexing

namespace FrameData

variable {K B I H X T U N L R : Type}
variable [Fintype B] [Fintype H] [Fintype X] [DecidableEq X] [Fintype T] [Fintype U]
variable [DecidableEq U] [Fintype N] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
variable {ℓ : ℝ} (F : FrameData K B I H X T U N L R ℓ)
variable {Z : Type} [Fintype Z] [Fintype K] (D : K → X → L → Z → Z → ℂ)

theorem columns_apply (v : K × X × L × Z × U × R → ℂ) (p : (H × T × N) × Z) :
    (∑ i, F.columns D p i * v i) = ∑ a, F.groupOutput D (unpack v) a p := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_prod_type, classOutput, class_map_swap]
  simp only [columns, unpack, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

variable [Fintype I] [DecidableEq B] [DecidableEq Z]
variable {D : K → X → L → Z → Z → ℂ} {k : ℕ} {err : ℝ}

/-- The only remaining estimate is on the sum of ordered pairs of
groups in distinct batches, for arbitrary per-class supports. -/
theorem flat_rip (hd : ClassData D)
    (hc : ∀ f, SmallClasses k f →
      ‖F.crossSum D f‖ ≤ err * ∑ a, ∑ s, ∑ τ, ∑ x, en (f a s τ x)) :
    FlatRIP (F.columns D) k (4/3 * gramCut N (L × R) + err) := by
  refine ⟨F.columns_flat hd, ?_⟩
  intro A hA v hv
  simp only [F.columns_apply,unpack_energy v]
  exact F.energy_bound hd (unpack v) (hc _ (unpack_small hA hv))

end FrameData
end
end ExplicitRIP.SignList

#print axioms ExplicitRIP.SignList.unpack_small
#print axioms ExplicitRIP.SignList.FrameData.columns_apply
#print axioms ExplicitRIP.SignList.FrameData.flat_rip

