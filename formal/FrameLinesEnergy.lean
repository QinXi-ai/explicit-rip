import FrameLinesBase

/-! # Energy and first-seed ranges under the change of line coordinates -/

open Finset ExplicitRIP.Geometry ExplicitRIP.Assembly
open scoped Classical

namespace ExplicitRIP.Frame
noncomputable section

variable {K S L ι R E : Type} {m : ℕ}

lemma planePart_cut [NormedAddCommGroup E] (A : S → L → V K m → Plane K m → Prop)
    (f : Signal K m S L ι R E) (r : S) (σ : L) (y : V K m) (l : ι) (k : R) :
    planePart (signalCut A f) r σ y l k = cut (A r σ y) (planePart f r σ y l k) := rfl

section Sums
variable [Fintype K] [Fintype ι] [Fintype R]

/-- The common coordinate order is (X,y,p₀,l). Each plane estimate fixes y,l,k. -/
lemma sum_coord (f : Coord K m ι → R → ℝ) :
    (∑ z, ∑ k, f z k) = ∑ y, ∑ l, ∑ k, ∑ p, ∑ X, f (X,y,p,l) k := by
  let e : (V K m × ι × R × V K m × V K m) ≃ (Coord K m ι × R) :=
    ⟨fun x ↦ ((x.2.2.2.2,x.1,x.2.2.2.1,x.2.1),x.2.2.1),
      fun z ↦ (z.1.2.1,z.1.2.2.2,z.2,z.1.2.2.1,z.1.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h := e.sum_comp (fun z ↦ f z.1 z.2)
  simpa [Fintype.sum_prod_type, e] using h.symm

lemma sum_points (f : Point K m → ι → R → ℝ) :
    (∑ x, ∑ l, ∑ k, f x l k) = ∑ y, ∑ l, ∑ k, ∑ p : Plane K m, f (p.1,y,p.2) l k := by
  let e : (V K m × ι × R × Plane K m) ≃ (Point K m × ι × R) :=
    ⟨fun x ↦ ((x.2.2.2.1,x.1,x.2.2.2.2),x.2.1,x.2.2.1),
      fun z ↦ (z.1.2.1,z.2.1,z.2.2,z.1.1,z.1.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have h := e.sum_comp (fun z ↦ f z.1 z.2.1 z.2.2)
  simpa [Fintype.sum_prod_type, e] using h.symm

lemma sum_swapCoord {A : Type*} [AddCommMonoid A] (f : Coord K m ι → A) :
    ∑ z, f (swapCoord z) = ∑ z, f z :=
  Equiv.sum_comp (⟨swapCoord, swapCoord, swapCoord_swap, swapCoord_swap⟩ :
    Coord K m ι ≃ Coord K m ι) f

variable [Fintype S] [Fintype L]

lemma signalEnergy_planes [Norm E] (f : Signal K m S L ι R E) :
    signalEnergy f = ∑ r, ∑ σ, ∑ y, ∑ l, ∑ k, en (planePart f r σ y l k) := by
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun σ _ ↦ ?_
  exact sum_points (fun x l k ↦ ‖f r σ x l k‖^2)

lemma signalCut_le [NormedAddCommGroup E] (A : S → L → V K m → Plane K m → Prop)
    (f : Signal K m S L ι R E) : signalEnergy (signalCut A f) ≤ signalEnergy f := by
  rw [signalEnergy_planes, signalEnergy_planes]
  exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
    sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ cut_le _ _

end Sums

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Q : S → E →ₗ[ℂ] E} {f : Signal K m S L ι R E}

lemma signalInSeed.cut (hf : signalInSeed Q f) (A : S → L → V K m → Plane K m → Prop) :
    signalInSeed Q (signalCut A f) := by
  intro r σ x l k
  unfold signalCut
  split <;> simp [hf r σ x l k]

variable [Field K] [Fintype K] [Algebra (ZMod 2) K] {t : K}

lemma rightTransform_line (t : K) (B : S → L → V K m → Mtx K m)
    (f : Signal K m S L ι R E) (r : S) (σ : L) (z : Coord K m ι) (k : R) :
    rightTransform t B f r σ z k = lineFourier t z.2.1
      (lineSlice t (rightIntercept t B r σ z) (planePart f r σ z.2.1 z.2.2.2 k)) z.1 := rfl

lemma signalInSeed.right (hf : signalInSeed Q f) (t : K) (B : S → L → V K m → Mtx K m) :
    InSeed Q (rightTransform t B f) := by
  intro r σ z k
  simp only [rightTransform, ← common_map, hf r σ]

lemma signalInSeed.left (hf : signalInSeed Q f) (t : K) (B : S → L → V K m → Mtx K m) :
    InSeed Q (leftTransform t B f) :=
  fun s τ z k ↦ hf.right t B s τ (swapCoord z) k

lemma signalInSeed.mixed (hf : signalInSeed Q f)
    (F : Coord K m ι → S → S → L → Prop) (t : K) (B : S → L → V K m → Mtx K m) (s : S) :
    InSeed Q (mixedInput F t B f s) := by
  intro r σ z k
  unfold mixedInput
  split
  · exact hf.right t B r σ z k
  · exact map_zero _

variable [Fintype ι] [Fintype R]

lemma sum_intercept (t : K) (B : S → L → V K m → Mtx K m) (r : S) (σ : L)
    (w : V K m → ι → R → V K m → V K m → ℝ) :
    (∑ z : Coord K m ι, ∑ k, w z.2.1 z.2.2.2 k (rightIntercept t B r σ z) z.1) =
      ∑ y, ∑ l, ∑ k, ∑ p, ∑ X, w y l k p X := by
  rw [sum_coord]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm, sum_comm (f := fun p X ↦ w y l k p X)]
  exact sum_congr rfl fun X _ ↦ (shiftEquiv t (B r σ y) (X+y)).sum_comp
    (fun p ↦ w y l k p X)

variable [Fintype S] [Fintype L]

theorem rightTransform_energy [DecidableEq K] (ht : t ≠ 0) (B : S → L → V K m → Mtx K m)
    (f : Signal K m S L ι R E) : groupEnergy (rightTransform t B f) = signalEnergy f := by
  rw [signalEnergy_planes]
  refine sum_congr rfl fun r _ ↦ sum_congr rfl fun σ _ ↦ ?_
  refine (sum_intercept t B r σ (fun y l k p X ↦
    ‖lineFourier t y (lineSlice t p (planePart f r σ y l k)) X‖^2)).trans ?_
  simp only [plane_energy ht]

theorem leftTransform_energy [DecidableEq K] (ht : t ≠ 0) (B : S → L → V K m → Mtx K m)
    (f : Signal K m S L ι R E) : groupEnergy (leftTransform t B f) = signalEnergy f := by
  rw [← rightTransform_energy ht B f]
  exact sum_congr rfl fun s _ ↦ sum_congr rfl fun τ _ ↦
    sum_swapCoord (fun z ↦ ∑ k, ‖rightTransform t B f s τ z k‖^2)

end
end ExplicitRIP.Frame

#print axioms ExplicitRIP.Frame.rightTransform_energy
#print axioms ExplicitRIP.Frame.leftTransform_energy
#print axioms ExplicitRIP.Frame.signalInSeed.mixed
