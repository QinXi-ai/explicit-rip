import WordField
import EntryAlgorithmFrequency

/-! # Reading the vector indices and evaluating the middle sign

Each coordinate is read in the same radix as vectorIndex. The matrix is
queried entry by entry inside a dot product.
-/

open ExplicitRIP.Geometry ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm
open scoped Matrix

namespace ExplicitRIP.Bounded.AtomWord

variable {I J : Type} {x n r j : I → ℕ} {y : J → ℕ}

structure ReadVec (x : I → ℕ) {n r : I → ℕ} (v : ∀ i, V (Binary.Scalar (n i)) (r i)) : Prop where
  apply : ∀ {J : Type} {y : J → ℕ} (b : J → I), PT y (fun k ↦ x (b k)) →
    (t : ∀ k, Fin (r (b k))) → PT y (fun k ↦ (t k).val) →
    PF y (fun k ↦ v (b k) (t k))

namespace ReadVec

theorem ofIndex {v : ∀ i, V (Scalar (j i)) (r i)}
    (hQ : PT x (fun i ↦ Q (j i))) (hsize : PT x (fun i ↦ Q (j i) ^ r i))
    (hv : PT x (fun i ↦ (vectorIndex (j i) (r i) (v i)).val)) : ReadVec x v := by
  constructor
  intro J y b hb t ht
  exact PT.digit (v := fun k u ↦ finCongr (Q_bits (j (b k))).symm
    (Binary.code _ (v (b k) u))) (t := t)
    (hv.pull b hb) (hQ.pull b hb) (hsize.pull b hb) ht

variable {v w : ∀ i, V (Binary.Scalar (n i)) (r i)}

theorem pull (hv : ReadVec x v) (b : J → I) (hb : PT y (fun k ↦ x (b k))) :
    ReadVec y (fun k ↦ v (b k)) :=
  ⟨fun c hc ↦ hv.apply (fun k ↦ b (c k)) (hb.pull c hc)⟩

theorem get (hv : ReadVec x v) {t : ∀ i, Fin (r i)} (ht : PT x (fun i ↦ (t i).val)) :
    PF x (fun i ↦ v i (t i)) :=
  hv.apply id (PT.input x) _ ht

variable [∀ i, NeZero (n i)]

theorem dot (hv : ReadVec x v) (hw : ReadVec x w) (hn : Degree x n) (hr : PT x r) :
    PF x (fun i ↦ v i ⬝ᵥ w i) := by
  refine PF.sumFin (fun i t ↦ v i t * w i t) hn hr ?_
  intro J y b hb t ht
  exact (hv.apply b hb t ht).mul (hw.apply b hb t ht) (hn.pull b hb)

theorem mulVec (hv : ReadVec x v) (hn : Degree x n) (hr : PT x r)
    {B : ∀ i, Mtx (Binary.Scalar (n i)) (r i)}
    (hB : ∀ {J : Type} {y : J → ℕ} (b : J → I), PT y (fun k ↦ x (b k)) →
      (u t : ∀ k, Fin (r (b k))) → PT y (fun k ↦ (u k).val) → PT y (fun k ↦ (t k).val) →
      PF y (fun k ↦ B (b k) (u k) (t k))) :
    ReadVec x (fun i ↦ B i *ᵥ v i) := by
  constructor
  intro J y b hb u hu
  have hrow : ReadVec y (fun k ↦ B (b k) (u k)) := by
    constructor
    intro K z c hc t ht
    exact hB (fun l ↦ b (c l)) (hb.pull c hc) (fun l ↦ u (c l)) t (hu.pull c hc) ht
  exact hrow.dot (hv.pull b hb) (hn.pull b hb) (hr.pull b hb)

end ReadVec

theorem middle [∀ i, NeZero (n i)] (hn : Degree x n) (hr : PT x r)
    {g : ∀ i, Binary.Scalar (n i)}
    {B : ∀ i, V (Binary.Scalar (n i)) (r i) → Mtx (Binary.Scalar (n i)) (r i)}
    {p w : ∀ i, Point (Binary.Scalar (n i)) (r i)}
    (hg : PF x g)
    (hp₁ : ReadVec x (fun i ↦ (p i).1)) (hp₂ : ReadVec x (fun i ↦ (p i).2.1))
    (hp₃ : ReadVec x (fun i ↦ (p i).2.2))
    (hw₁ : ReadVec x (fun i ↦ (w i).1)) (hw₂ : ReadVec x (fun i ↦ (w i).2.1))
    (hw₃ : ReadVec x (fun i ↦ (w i).2.2))
    (hB : ∀ {J : Type} {y : J → ℕ} (b : J → I), PT y (fun k ↦ x (b k)) →
      (u t : ∀ k, Fin (r (b k))) → PT y (fun k ↦ (u k).val) → PT y (fun k ↦ (t k).val) →
      PF y (fun k ↦ B (b k) (w (b k)).2.1 (u k) (t k))) :
    PB x (fun i ↦ Binary.middleBit (g i) (B i) (p i) (w i) = true) := by
  have h₁ := (hg.pow (PT.const x 2) hn).mul (hp₁.dot hp₂ hn hr) hn
  have h₂ := hp₁.dot (hp₃.mulVec hn hr (B := fun i ↦ B i (w i).2.1) hB) hn hr
  have h₃ := hg.mul (hp₂.dot hp₃ hn hr) hn
  have h₄ := hw₁.dot hp₁ hn hr
  have h₅ := hw₂.dot hp₂ hn hr
  have h₆ := hw₃.dot hp₃ hn hr
  exact (((((h₁.add h₂ hn).add h₃ hn).add h₄ hn).add h₅ hn).add h₆ hn).traceZero hn

end ExplicitRIP.Bounded.AtomWord

#print axioms ExplicitRIP.Bounded.AtomWord.ReadVec.ofIndex
#print axioms ExplicitRIP.Bounded.AtomWord.ReadVec.mulVec
#print axioms ExplicitRIP.Bounded.AtomWord.middle
