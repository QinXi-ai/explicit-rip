import PlanBase

/-! # A common cover of the heavy lines on each right plane

A tag specifies the entire left class and the colors of both sides.
Once y and the tag are fixed, the heavy label recovers the intercept.
The cover contains every point of every resulting line, independently
of the coefficient vector and the later marking choices.
-/

open Finset ExplicitRIP.Geometry ExplicitRIP.SignList ExplicitRIP.LineLists
open scoped Classical Matrix

namespace ExplicitRIP.RipSize.Data
noncomputable section

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable [Fintype ι] [DecidableEq ι] {c : ℝ} {j E : ℕ} (d : Data F ι c j E)

abbrev CandidateTag (F : Type) (j E : ℕ) :=
  (F × FirstSeed j × SecondSeed j) × ColorPair j E × ColorPair j E

include d in
theorem candidate_tag_card : Fintype.card (CandidateTag F j E) = A j E := by
  simp only [CandidateTag, ColorPair, FirstSeed, SecondSeed, FirstColor, SecondColor,
    Fintype.card_prod, Fintype.card_fin, d.hF, A, G, Z, sq, mul_assoc]

variable (I : Supports F ι j E)

private def pairMatrix (z : CandidateTag F j E) : Mtx F (m j E) :=
  d.colors.matrix z.2.1 + d.colors.matrix z.2.2

private def candidates : Candidates F j E := fun g r σ y ↦
  univ.biUnion fun z : CandidateTag F j E ↦
    (largeLabels (z.1.1+g) (d.pairMatrix z) (I z.1.1 z.1.2.1 z.1.2.2)
      (I g r σ) (localCutoff (T E))).image
      (fun l ↦ (z.1.1, rightLabel (z.1.1+g) (d.pairMatrix z) y l))

private lemma candidate_count (hI : Small I) (g : F) (r : FirstSeed j) (σ : SecondSeed j)
    (y : V F (m j E)) :
    (d.candidates I g r σ y).card ≤ A j E * heavyMax E := by
  unfold candidates
  refine card_biUnion_le.trans ?_
  rw [← d.candidate_tag_card, ← card_univ, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun z _ ↦ card_image_le.trans ?_
  exact heavy_card _ _ _ _ (hI _ _ _) (hI _ _ _) rfl

private lemma candidate_heavy (g : F) (r : FirstSeed j) (σ : SecondSeed j)
    (a : F) (s : FirstSeed j) (τ : SecondSeed j) (i w : Lines F (m j E))
    (hh : (d.contact a s τ g r σ).heavyAt (T E) (I a s τ) (I g r σ) i w) :
    (a,w.2) ∈ d.candidates I g r σ w.1 := by
  let z : CandidateTag F j E := ((a,s,τ), d.label a s τ i.1, d.label g r σ w.1)
  refine mem_biUnion.mpr ⟨z,mem_univ _,mem_image.mpr
    ⟨rightLabel (a+g) (d.pairMatrix z) w.1 w.2, hh, ?_⟩⟩
  exact Prod.ext rfl (rightLabel_twice _ _ _ _)

private def planeCover {k : ℕ} (g : F) (C : Finset (F × V F k)) : Finset (Plane F k) :=
  (C ×ˢ (univ : Finset (V F k))).image fun z ↦
    (z.1.2 + (z.1.1+g) • z.2, z.2)

omit [Algebra (ZMod 2) F] in
private lemma planeCover_card {k : ℕ} (g : F) (C : Finset (F × V F k)) :
    (planeCover g C).card ≤ C.card * Fintype.card (V F k) := by
  unfold planeCover
  refine card_image_le.trans_eq ?_
  rw [card_product, card_univ]

omit [Algebra (ZMod 2) F] in
private lemma planeCover_mem {k : ℕ} (g a : F) (C : Finset (F × V F k))
    (x : Plane F k) (hx : (a, intercept (a+g) x) ∈ C) : x ∈ planeCover g C := by
  refine mem_image.mpr ⟨((a,intercept (a+g) x),x.2),mem_product.mpr ⟨hx,mem_univ _⟩,?_⟩
  simp [intercept]

theorem covers (hI : Small I) :
    ∃ (C : Candidates F j E) (Spt : Slices F j E), d.Covers I C Spt := by
  refine ⟨d.candidates I, fun g r σ y ↦ planeCover g (d.candidates I g r σ y), ?_⟩
  constructor
  · intro g r σ y
    rw [d.admissible.V_card d.hF, secondAtom]
    refine le_trans ?_ d.admissible.ordinary_budget
    exact_mod_cast d.candidate_count I hI g r σ y
  · intro g r σ y
    rw [d.hF]
    apply d.admissible.occupancy
    refine (planeCover_card _ _).trans ?_
    rw [d.admissible.V_card d.hF]
    exact Nat.mul_le_mul_right _ (d.candidate_count I hI g r σ y)
  · exact fun g r σ a _ ↦ d.candidate_heavy I g r σ a
  · exact fun g _ _ _ a x hx ↦ planeCover_mem g a _ x hx

end
end ExplicitRIP.RipSize.Data

#print axioms ExplicitRIP.RipSize.Data.candidate_tag_card
#print axioms ExplicitRIP.RipSize.Data.covers
