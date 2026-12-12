import BoundedFin
import WordPencilOrder

/-! # Uniform bounded programs on changing finite alphabets -/

open ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

open Pencils

variable {I J : Type} {x : I → ℕ} {y : J → ℕ} {A : I → Type}

/-- The index of an element in the order used by the algorithm. -/
def PL (x : I → ℕ) (X : ∀ i, Listing (A i)) (a : ∀ i, A i) : Prop :=
  PT x (fun i ↦ ((X i).index (a i)).val)

namespace PL

variable {X : ∀ i, Listing (A i)} {a b : ∀ i, A i}

theorem pull (ha : PL x X a) (r : J → I) (hr : PT y (fun j ↦ x (r j))) :
    PL y (fun j ↦ X (r j)) (fun j ↦ a (r j)) := PT.pull ha r hr

theorem eq (ha : PL x X a) (hb : PL x X b) : PB x (fun i ↦ a i = b i) :=
  (PT.eq ha hb).congr fun i ↦ Fin.ext_iff.symm.trans (X i).index.injective.eq_iff

theorem congr (ha : PL x X a) (e : ∀ i, a i = b i) : PL x X b := funext e ▸ ha

theorem ofIndex (t : ∀ i, Fin (X i).size) (ht : PT x (fun i ↦ (t i).val)) :
    PL x X (fun i ↦ (X i).index.symm (t i)) :=
  ht.congr fun i ↦ by rw [Equiv.apply_symm_apply]

theorem all (X : ∀ i, Listing (A i)) (p : ∀ i, A i → Prop)
    (hs : PT x (fun i ↦ (X i).size))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, A (r j)) → PL y (fun j ↦ X (r j)) a →
      PB y (fun j ↦ p (r j) (a j))) : PB x (fun i ↦ ∀ a, p i a) := by
  refine (PB.allFin (fun i t ↦ p i ((X i).index.symm t)) hs ?_).congr ?_
  · intro J y r hr t ht
    exact h r hr _ (ofIndex t ht)
  · intro i
    exact (X i).index.symm.surjective.forall.symm

theorem ex (X : ∀ i, Listing (A i)) (p : ∀ i, A i → Prop)
    (hs : PT x (fun i ↦ (X i).size))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, A (r j)) → PL y (fun j ↦ X (r j)) a →
      PB y (fun j ↦ p (r j) (a j))) : PB x (fun i ↦ ∃ a, p i a) := by
  refine (PB.exFin (fun i t ↦ p i ((X i).index.symm t)) hs ?_).congr ?_
  · intro J y r hr t ht
    exact h r hr _ (ofIndex t ht)
  · intro i
    exact (X i).index.symm.surjective.exists.symm

theorem find (X : ∀ i, Listing (A i)) (a : ∀ i, A i)
    (hs : PT x (fun i ↦ (X i).size))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (b : ∀ j, A (r j)) → PL y (fun j ↦ X (r j)) b →
      PB y (fun j ↦ b j = a (r j))) : PL x X a := by
  refine PT.findFin (fun i ↦ (X i).index (a i)) hs ?_
  intro J y r hr t ht
  exact (h r hr _ (ofIndex t ht)).congr fun j ↦ (X (r j)).index.symm_apply_eq

theorem pick [∀ i, Zero (A i)] (X : ∀ i, Listing (A i)) (p : ∀ i, A i → Prop)
    [∀ i, DecidablePred (p i)] (hs : PT x (fun i ↦ (X i).size))
    (hz : PL x X (fun _ ↦ 0))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (a : ∀ j, A (r j)) → PL y (fun j ↦ X (r j)) a →
      PB y (fun j ↦ p (r j) (a j))) : PL x X (fun i ↦ (X i).pick (p i)) := by
  refine find X _ hs ?_
  intro J y r hr a ha
  have hpa := h r hr a ha
  refine ((hpa.or (ha.eq (hz.pull r hr))).and ?_).congr
    (fun j ↦ (eq_pick_iff (X (r j)) (p (r j)) (a j)).symm)
  refine all (fun j ↦ X (r j)) _ (hs.pull r hr) ?_
  intro K z u hu b hb
  have hpb := h (fun k ↦ r (u k)) (hr.pull u hu) b hb
  exact hpb.imp ((hpa.pull u hu).and (PT.le (ha.pull u hu) hb))

variable {n : I → ℕ} {v : ∀ i, Fin (n i) → A i} {t : ∀ i, Fin (n i)}

theorem digit (hv : PL x (fun i ↦ (X i).words (n i)) v)
    (hk : PT x (fun i ↦ (X i).size)) (hs : PT x (fun i ↦ (X i).size ^ n i))
    (ht : PT x (fun i ↦ (t i).val)) : PL x X (fun i ↦ v i (t i)) :=
  PT.digit (v := fun i j ↦ (X i).index (v i j)) (t := t) hv hk hs ht

theorem vector (X : ∀ i, Listing (A i)) (v : ∀ i, Fin (n i) → A i)
    (hn : PT x n) (hk : PT x (fun i ↦ (X i).size))
    (hs : PT x (fun i ↦ (X i).size ^ n i))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun j ↦ x (r j)) →
      (t : ∀ j, Fin (n (r j))) → PT y (fun j ↦ (t j).val) →
      PL y (fun j ↦ X (r j)) (fun j ↦ v (r j) (t j))) :
    PL x (fun i ↦ (X i).words (n i)) v :=
  PT.vector (fun i j ↦ (X i).index (v i j)) hn hk hs h

end PL
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PL.pick
#print axioms ExplicitRIP.Bounded.PL.digit
#print axioms ExplicitRIP.Bounded.PL.vector
