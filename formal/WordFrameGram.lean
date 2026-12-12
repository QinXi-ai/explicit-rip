import WordFrameInteger
import WordFrameSizes

/-! # Bounded evaluation of lattice points and full Gram tests -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.SignAlgorithm

namespace ExplicitRIP.Bounded.FrameSearch

variable {I : Type} {x j : I → ℕ}

section Lattice

variable {A : I → Type} [∀ i, Code (A i)] [∀ i, Fintype (A i)] {z : ∀ i, Box (A i)}

theorem W.value {a : ∀ i, A i} (hz : W x z) (ha : W x a)
    (hn : PT x (fun i ↦ size (A i))) (hb : PT x (fun i ↦ size (Box (A i)))) :
    Z x (fun i ↦ unbox (z i) (a i)) := by
  have hcard := hn.congr fun i ↦ size_eq (A i)
  have halpha := ((PT.const x 16).mul hcard).add (PT.const x 1)
  have ht := hz.call ha halpha hb
  exact (Z.nat ht.val).sub ((Z.const x 8).mul (Z.nat hcard))

theorem W.normSq (hz : W x z) (hn : PT x (fun i ↦ size (A i)))
    (hb : PT x (fun i ↦ size (Box (A i)))) :
    Z x (fun i ↦ ∑ a, unbox (z i) a ^ 2) := by
  refine Z.sum _ hn ?_
  intro J y r hr a ha
  exact ((hz.pull r hr).value ha (hn.pull r hr) (hb.pull r hr)).square

theorem W.inBox (hz : W x z) (hn : PT x (fun i ↦ size (A i)))
    (hb : PT x (fun i ↦ size (Box (A i)))) : PB x (fun i ↦ inside (z i)) :=
  (hz.normSq hn hb).le ((Z.const x 64).mul (Z.nat (hn.congr fun i ↦ size_eq (A i))))

theorem W.dot {s : ∀ i, A i → Bool} (hz : W x z)
    (hn : PT x (fun i ↦ size (A i))) (hb : PT x (fun i ↦ size (Box (A i))))
    (h : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun t ↦ x (r t)) →
      (a : ∀ t, A (r t)) → W y a → PB y (fun t ↦ s (r t) (a t) = true)) :
    Z x (fun i ↦ dot (unbox (z i)) (s i)) := by
  unfold SignAlgorithm.dot
  refine Z.sum _ hn ?_
  intro J y r hr a ha
  exact (Z.sign (h r hr a ha)).mul ((hz.pull r hr).value ha (hn.pull r hr) (hb.pull r hr))

end Lattice

namespace Ready

variable (h : Ready x j)
include h

theorem rowCard : PT x (fun i ↦ Fintype.card (MaskRow (j i))) :=
  h.rowsS.run.congr fun _ ↦ (Fintype.card_fin _).symm

theorem gramValue {s : ∀ i, GroupTable (j i)} {z : ∀ i, Box (PairX (j i))}
    (hs : W x s) (hz : W x z) : Z x (fun i ↦ gramInt (s i) (unbox (z i))) := by
  unfold gramInt
  refine Z.sub (Z.sum _ h.rowsS.run ?_) ((Z.nat h.rowCard).mul (hz.normSq h.pairX h.gramBox))
  intro J y r hr n hn
  have hy := h.pull r hr
  have ht := (hs.pull r hr).call hn hy.rowSigns hy.groupTable
  refine Z.square (W.dot (hz.pull r hr) hy.pairX hy.gramBox ?_)
  intro M w t htw a ha
  exact ((ht.pull t htw).call ha (PT.const w 2) (hy.rowSigns.pull t htw)).bit

theorem gramTest {s : ∀ i, GroupTable (j i)} {z : ∀ i, Box (PairX (j i))}
    (hs : W x s) (hz : W x z) : PB x (fun i ↦
      gramOK (Fintype.card (MaskRow (j i))) (Fintype.card (PairX (j i)))
        (gramInt (s i) (unbox (z i))) = true) := by
  simp only [gramOK,decide_eq_true_eq]
  have hm := Z.nat h.pairCard.run
  exact (h.gramValue hs hz).square.le
    (((((Z.const x 64).mul hm).mul (Z.const x 256)).square.mul (Z.nat h.rowCard)).mul hm)

theorem allGrams {σ : ∀ i, Second (j i)} (hσ : W x σ) :
    PB x (fun i ↦ ∀ g (z : Box (PairX (j i))), inside z →
      gramOK (Fintype.card (MaskRow (j i))) (Fintype.card (PairX (j i)))
        (gramInt (σ i g) (unbox z)) = true) := by
  refine every _ h.group ?_
  intro J y r hr g hg
  have hy := h.pull r hr
  have hs := (hσ.pull r hr).call hg hy.groupTable hy.second
  refine every _ hy.gramBox ?_
  intro M w t ht z hz
  have hw := hy.pull t ht
  exact (hz.inBox hw.pairX hw.gramBox).imp (hw.gramTest (hs.pull t ht) hz)

end Ready
end ExplicitRIP.Bounded.FrameSearch

#print axioms ExplicitRIP.Bounded.FrameSearch.Ready.allGrams
