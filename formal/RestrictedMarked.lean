import RestrictedOccupancy

/-! # One choice of marks for all signals and all tests -/

open Finset
open scoped Matrix Classical ComplexConjugate

namespace ExplicitRIP.Geometry
noncomputable section

open ExplicitRIP.Assembly ExplicitRIP.Marking

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {m b : ℕ}
variable {S : Finset (Plane K m)} {T : Finset K} {g : K} {U : K → Submodule K (V K m)}
variable {u δ : ℝ} {cost : K × V K m → ℝ}

/-- A certificate fixed from the original support. The signal can be
chosen after the marks, and the candidate lines can be an overestimate. -/
structure Marks (S : Finset (Plane K m)) (T : Finset K) (g : K)
    (U : K → Submodule K (V K m)) (b : ℕ) (u δ : ℝ) (cost : K × V K m → ℝ) where
  first : Plane K m → Finset K
  recorded : Plane K m → Finset K
  hfirst : ∀ x, (first x).card ≤ 1
  hrec : ∀ x, (recorded x).card < 2*b
  hcost : ∀ a ∈ T, ∀ p, cost (a,p) * ((S.filter fun x ↦
    onSlice g (a,p) x ∧ a ∉ first x).card:ℝ) < δ
  hcos : ∀ a ∈ T, ∀ p l, ((residualCoset S recorded g a (U a) p l).card:ℝ) ≤
    u * Fintype.card (U a)

theorem marks_exist {κ : Type} {r : ℕ} (φ : Blocks b κ K ≃ₗ[K] V K m)
    (hb : 0 < b) (hr : 0 < r) (hsmall : S.card * Fintype.card K^(2*b) < r^(2*b))
    (hδ : 0 < δ) (hcost : ∀ a ∈ T, ∀ p, 0 ≤ cost (a,p))
    (hsum : ∑ a ∈ T, ∑ p, cost (a,p) < δ)
    (hu : ∀ a ∈ T, ((r-1 : ℕ):ℝ) ≤ u * Fintype.card (dirSpace φ a)) :
    Nonempty (Marks S T g (dirSpace φ) b u δ cost) := by
  obtain ⟨A,hA,_,hc⟩ := mark_slice_lines S T (T ×ˢ (univ : Finset (V K m))) g cost
    (fun _ hi ↦ (mem_product.mp hi).1) hδ (fun _ hi ↦ hcost _ (mem_product.mp hi).1 _)
    (by rw [sum_product]; exact hsum)
  obtain ⟨M,hM,_,hm⟩ := mark_planes φ S T g hb hr hsmall
  refine ⟨⟨A,M, fun x ↦ (hA x).2, fun x ↦ (hM x).2, ?_, ?_⟩⟩
  · exact fun a ha p ↦ hc (a,p) (mem_product.mpr ⟨ha, mem_univ p⟩)
  · intro a ha p l
    have h := lt_of_le_of_lt (residualCoset_bound S M g a (dirSpace φ a) p l)
      (hm a ha (atLine g a p l))
    exact le_trans (Nat.cast_le.mpr (Nat.le_sub_one_of_lt h)) (hu a ha)

def Marks.exc (M : Marks S T g U b u δ cost) (C : Finset (K × V K m)) :=
  special (candidateDirections C g) M.first

variable [Algebra (ZMod 2) K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {B Ω R Y : Type} [Fintype B] [Fintype Ω] [Fintype R] [Nonempty R] [DecidableEq Y]

set_option maxHeartbeats 800000 in
theorem Marks.mixed (M : Marks S T g U b u δ cost) (C : Finset (K × V K m))
    {C₀ μ L : ℝ} {Z : R → Ω → Y} (h : FirstHits Z u L μ)
    (hC : 0 ≤ C₀) (hμ : 0 ≤ μ)
    {batch : K → B} {P : K → R → E →ₗ[ℂ] E}
    (hc : Compress T batch P (fun v ↦ ‖v‖^2) C₀)
    (hpart : ∀ a ∈ T, ∀ v, ∑ s, ‖P a s v‖^2 ≤ ‖v‖^2)
    (ht : ∀ a ∈ T, a+g ≠ 0) (y : V K m)
    (i : ∀ a, Freq (U a) ≃ Ω)
    (Vb : B → Submodule K (V K m)) (hU : ∀ a ∈ T, U a ≤ Vb (batch a))
    (D : K → V K m → Finset Y)
    (hcos : ∀ a ∈ T, OnCosets (Vb (batch a)) (D a))
    (hD : ∀ a ∈ T, ∀ p, ((D a p).card:ℝ) ≤ L)
    (w : Plane K m → E) (hs : ∀ x ∉ S, w x = 0) :
    ∑ a ∈ T, ∑ s, en (pointwise (P a s)
      (tests U i Z (fun a p _ ↦ D a p) (fun a ↦ a+g) y a s
        (cut (unrecorded (M.exc C) M.recorded a) w))) ≤
          mixedCost C₀ μ (2*b+2) (Fintype.card B) T.card * en w := by
  refine mixed_plane (H:=2*(b:ℝ)+2) (P:=P) (t:=fun a ↦ a+g) h hC hμ hc hpart ht y U i Vb hU
    (fun a p _ ↦ D a p) ?_ (fun a ha p _ ↦ hD a ha p) w
    (fun a ↦ cut (unrecorded (M.exc C) M.recorded a) w)
    (fun _ _ ↦ cut_le _ _) ?_
    (fun a ↦ residualCoset S M.recorded g a (U a)) ?_ M.hcos
  · intro a ha p v hv
    simp only [hcos a ha p v hv]
  · exact (cut_costs T C g M.first M.recorded M.hfirst M.hrec w).2.2
  · exact fun a _ ↦ residualCoset_support S M.recorded (M.exc C) g a (U a) w hs

omit [Fintype B] [Fintype Ω] in
theorem Marks.ordinary (M : Marks S T g U b u δ cost) (C : Finset (K × V K m))
    {A I : Type} [Fintype A] [Fintype I] {u' L μ L' : ℝ} {n : ℕ} {Z : R → V K m → Y}
    (h : SecondHits Z u' L μ n) (hμ : 0 ≤ μ) (hC : (C.card:ℝ) ≤ u' * Fintype.card (V K m))
    {a : K} (ht : a+g ≠ 0) (ha : Fintype.card A ≤ n)
    (ψ : V K m → A) (D : V K m → I → A → Finset Y)
    (hD : ∀ p j z, ((D p j z).card:ℝ) ≤ L') (hB : Fintype.card I * L' ≤ L)
    (y : V K m) (w : Plane K m → E) (hs : ∀ x ∉ S, w x = 0) :
    let w' := cut (ordinaryOn g C (M.exc C) a) w
    ∑ p, ∑ X, (degree Z ψ (D p) X : ℝ) * ‖lineFourier (a+g) y (lineSlice (a+g) p w') X‖^2 ≤
      μ * Fintype.card R * en w := by
  intro w'
  refine (degree_en h ht ha ψ D hD hB y w' (residualLine S (M.exc C) C g a)
    (residualLine_support S (M.exc C) C g a w hs) ?_).trans
    (mul_le_mul_of_nonneg_left (cut_le _ _) (by positivity))
  exact fun p ↦ (Nat.cast_le.mpr (residualLine_bound S M.first C g a p)).trans hC

end
end ExplicitRIP.Geometry

#print axioms ExplicitRIP.Geometry.marks_exist
#print axioms ExplicitRIP.Geometry.Marks.mixed
#print axioms ExplicitRIP.Geometry.Marks.ordinary
