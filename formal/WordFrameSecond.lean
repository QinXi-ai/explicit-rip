import SignAlgorithmFrame
import SignAlgorithmGramSize

/-! # Full second-stage arrays with bounded integer grid coordinates -/

open Finset Real ExplicitRIP.SignTest ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded.FrameSearch

abbrev Box (X : Type) [Fintype X] := X → Fin (16 * Fintype.card X + 1)

section Box

variable {X : Type} [Fintype X]

def unbox (z : Box X) (x : X) : ℤ :=
  ((z x).val : ℤ) - 8 * Fintype.card X

def inside (z : Box X) : Prop :=
  ∑ x, unbox z x ^ 2 ≤ (64 : ℤ) * Fintype.card X

lemma unbox_bound (z : Box X) (x : X) : (unbox z x).natAbs ≤ 8 * Fintype.card X := by
  have h := (z x).isLt
  unfold unbox
  omega

variable [DecidableEq X]

lemma inside_iff (z : Box X) : inside z ↔ unbox z ∈ lattice X := by
  rw [inside,mem_lattice]
  norm_cast

lemma inside_net (z : Box X) (hz : inside z) : point (unbox z) ∈ net X :=
  mem_image_of_mem _ ((inside_iff z).mp hz)

lemma realize {u : X → ℝ} (hu : u ∈ net X) :
    ∃ z : Box X, inside z ∧ point (unbox z) = u := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  let z : Box X := fun x ↦ ⟨(w x + 8 * (Fintype.card X : ℤ)).toNat, by
    have h := coordinate_bound hw x
    omega⟩
  have h : unbox z = w := by
    funext x
    have hs := coordinate_bound hw x
    unfold unbox z
    dsimp only
    omega
  exact ⟨z,(inside_iff z).mpr (by rw [h]; exact hw),by rw [h]; rfl⟩

lemma realize_blocks {I : Type} (P : Finset I) (u : I → X → ℝ)
    (hu : ∀ i ∈ P, u i ∈ net X) :
    ∃ z : I → Box X, (∀ i, inside (z i)) ∧ ∀ i ∈ P, point (unbox (z i)) = u i := by
  classical
  let u' := fun i ↦ if i ∈ P then u i else point (fun _ ↦ 0)
  have h (i : I) : u' i ∈ net X := by
    by_cases hi : i ∈ P
    · simpa only [u',ite_eq_left hi] using hu i hi
    · simp only [u',ite_eq_right hi]
      exact mem_image_of_mem _ (mem_lattice.mpr (by simp))
  choose z hz he using fun i ↦ realize (h i)
  exact ⟨z,hz,fun i hi ↦ by simpa only [u',ite_eq_left hi] using he i⟩

end Box

abbrev MaskTrial (I R : Type) [Fintype R] :=
  Finset I × Finset I × Finset (I × I) × (I → Box R) × (I → Box R)

variable {G N I R : Type} [Fintype N] [Fintype I] [Fintype R]

def maskTest (l : ℕ) (s t : Seeds N I R) (c : MaskTrial I R) : Prop :=
  let P := c.1
  let S := c.2.1
  let M := c.2.2.1
  let u := c.2.2.2.1
  let v := c.2.2.2.2
  M ⊆ P ×ˢ S → (∀ i, inside (u i)) → (∀ i, inside (v i)) →
    crossOK (Fintype.card N) (Fintype.card R) P.card S.card M.card l
      (crossInt s t M (unbox ∘ u) (unbox ∘ v)) = true

def passes (l : ℕ) (σ : G → Seeds N I R) : Prop :=
  (∀ g (z : Box (I × R)), inside z →
    gramOK (Fintype.card N) (Fintype.card (I × R)) (gramInt (σ g) (unbox z)) = true) ∧
  (∀ g a, g ≠ a → ∀ c : MaskTrial I R, maskTest l (σ g) (σ a) c)

variable [DecidableEq I] [DecidableEq R] [Nonempty I] [Nonempty N] [Nonempty R]

theorem passes_iff (l : ℕ) (σ : G → Seeds N I R)
    (hn : 65536 * Fintype.card (I × R) ≤ Fintype.card N) :
    passes l σ ↔ FamilyTests (l : ℝ) (fun g ↦ seed (σ g)) := by
  constructor
  · rintro ⟨hg,hc⟩
    have hgram (g : G) : GramTests (net (I × R)) (gramCut N (I × R)) (seed (σ g)) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := realize hx
      exact (gramOK_iff _ _).mp (hg g z hz)
    refine ⟨?_,hgram,fun g ↦ bounded_of_gram (gramCut_le_one hn) (hgram g),?_⟩
    · intro g n i
      cases h : σ g n i <;> simp [seed,sign,h]
    · intro g a hga P S M hm u v hu hv
      obtain ⟨z,hz,he⟩ := realize_blocks P u hu
      obtain ⟨w,hw,hf⟩ := realize_blocks S v hv
      have hat := hc g a hga (P,S,M,z,w) hm hz hw
      have heq : cross (seed (σ g)) (seed (σ a)) M u v =
          cross (seed (σ g)) (seed (σ a)) M (point ∘ (unbox ∘ z)) (point ∘ (unbox ∘ w)) := by
        refine sum_congr rfl fun e h ↦ ?_
        simp only [Function.comp_apply,he e.1 (mem_product.mp (hm h)).1,
          hf e.2 (mem_product.mp (hm h)).2]
      rw [heq]
      exact (crossOK_iff (σ g) (σ a) M (unbox ∘ z) (unbox ∘ w) P.card S.card l).mp hat
  · intro h
    refine ⟨fun g z hz ↦ (gramOK_iff _ _).mpr (h.gram g _ (inside_net z hz)),?_⟩
    rintro g a hga ⟨P,S,M,z,w⟩ hm hz hw
    exact (crossOK_iff (σ g) (σ a) M (unbox ∘ z) (unbox ∘ w) P.card S.card l).mpr
      (h.cross g a hga P S M hm _ _ (fun i _ ↦ inside_net _ (hz i))
        (fun i _ ↦ inside_net _ (hw i)))

end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.passes_iff
