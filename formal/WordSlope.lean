import WordSlopeTables

/-! # Reading a frequency and computing the restricted sampler input -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.Geometry
open scoped Matrix

namespace ExplicitRIP.Bounded.PT

variable {I : Type} {x j n E : I → ℕ}

private def digits {j n : ℕ} (v : V (Scalar j) n) (t : Fin n) : Fin (Q j) :=
  finCongr (Q_bits j).symm (Binary.code _ (v t))

theorem vectorDigit {v : ∀ i, V (Scalar (j i)) (n i)} {t : ∀ i, Fin (n i)}
    (hv : PT x (fun i ↦ (vectorIndex _ _ (v i)).val)) (hQ : PT x (fun i ↦ Q (j i)))
    (hs : PT x (fun i ↦ Q (j i) ^ n i)) (ht : PT x (fun i ↦ (t i).val)) :
    PF x (fun i ↦ v i (t i)) :=
  digit (v := fun i ↦ digits (v i)) (t := t) hv hQ hs ht

theorem vectorIndexOf (v : ∀ i, V (Scalar (j i)) (n i)) (hn : PT x n)
    (hQ : PT x (fun i ↦ Q (j i))) (hs : PT x (fun i ↦ Q (j i) ^ n i))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun k ↦ x (r k)) →
      (t : ∀ k, Fin (n (r k))) → PT y (fun k ↦ (t k).val) →
      PF y (fun k ↦ v (r k) (t k))) :
    PT x (fun i ↦ (vectorIndex _ _ (v i)).val) :=
  vector (fun i ↦ digits (v i)) hn hQ hs h

variable [∀ i, NeZero (j i)] {g : ∀ i, Scalar (j i)}

private lemma column (a : ∀ i, Admissible (j i) (E i))
    (hd : Degree x (fun i ↦ 80 * j i)) (hl : PT x (fun i ↦ m (j i) (E i) / b (j i)))
    (hg : PF x g) {k : ∀ i, Fin (m (j i) (E i) / b (j i))}
    {t : ∀ i, Fin (m (j i) (E i))}
    (hk : PT x (fun i ↦ (k i).val)) (ht : PT x (fun i ↦ (t i).val)) :
    PF x (fun i ↦ dirColumn (a i) (g i) (k i) (t i)) := by
  let p := fun i ↦ finProdFinEquiv.symm
    ((finCongr (Nat.mul_div_cancel' (a i).blocks_dvd)).symm (t i))
  have h₁ : PT x (fun i ↦ (p i).1.val) := ht.div hl
  have h₂ : PT x (fun i ↦ (p i).2.val) := ht.mod hl
  have hu : PF x (fun i ↦
      (Pi.single (k i) 1 : V (Scalar (j i)) (m (j i) (E i) / b (j i))) (p i).2) := by
    refine ((h₂.eq hk).fieldIte (PF.one hd) (PF.zero hd)).congr fun i ↦ ?_
    simp only [Pi.single_apply, Fin.ext_iff]
  exact (hg.pow ((PT.const x 2).mul h₁) hd).mul hu hd

theorem restriction (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ q (E i)))
    {v : ∀ i, V (Scalar (j i)) (m (j i) (E i))}
    (hg : PF x g) (hv : PT x (fun i ↦ (vectorIndex _ _ (v i)).val)) :
    PT x (fun i ↦ (Algorithm.restriction (a i) (g i) (v i)).val) := by
  obtain ⟨hb, hu, _, hd⟩ := Sampler.sizes a hj hE hq
  have hQ : PT x (fun i ↦ Q (j i)) := hb.pow_const 2
  have hm : PT x (fun i ↦ m (j i) (E i)) := (PT.const x 4000).mul (hE.div hj)
  have hl : PT x (fun i ↦ m (j i) (E i) / b (j i)) :=
    hm.div ((PT.const x 3200000).mul hb)
  have hfull : PT x (fun i ↦ Q (j i) ^ m (j i) (E i)) :=
    hq.congr fun i ↦ (a i).field_card.symm
  have hshort : PT x (fun i ↦ Q (j i) ^ (m (j i) (E i) / b (j i))) :=
    hu.size.congr fun i ↦ (a i).restriction_card.symm
  refine vectorIndexOf (fun i k ↦ dirColumn (a i) (g i) k ⬝ᵥ v i) hl hQ hshort ?_
  intro J y r hr k hk
  refine PF.sumFin (fun l t ↦ dirColumn (a (r l)) (g (r l)) (k l) t * v (r l) t)
    (hd.pull r hr) (hm.pull r hr) ?_
  intro K z u hz t ht
  have hp := hr.pull u hz
  have hc := column (fun i ↦ a (r (u i))) (hd.pull (r ∘ u) hp) (hl.pull (r ∘ u) hp)
    (hg.pull (r ∘ u) hp) (hk.pull u hz) ht
  have hw := vectorDigit (t := t) (hv.pull (r ∘ u) hp) (hQ.pull (r ∘ u) hp)
    (hfull.pull (r ∘ u) hp) ht
  exact hc.mul hw (hd.pull (r ∘ u) hp)

end ExplicitRIP.Bounded.PT

#print axioms ExplicitRIP.Bounded.PT.vectorDigit
#print axioms ExplicitRIP.Bounded.PT.vectorIndexOf
#print axioms ExplicitRIP.Bounded.PT.restriction
