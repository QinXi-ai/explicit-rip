import WordSlopeField

/-! # Horner evaluation and the slope quotient as bounded programs

The formula for Horner evaluation uses powers of the radix only at
indices strictly below the number of chunks. Even when the highest
coefficient is incomplete these powers are bounded by the input space.
-/

open ExplicitRIP.RipSize.Algorithm ExplicitRIP.Slope.Algorithm

namespace ExplicitRIP.Bounded.Sampler

private lemma radix_le {n s : ℕ} [NeZero s] (t : Fin (chunks n s)) :
    (2 ^ s) ^ t.val ≤ 2 ^ n := by
  have h : s * t.val < n := lt_of_not_ge fun h ↦
    t.isLt.not_ge ((chunks_le (NeZero.pos s)).mpr h)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) h.le

variable {I : Type} {x s n a : I → ℕ} {v : ∀ i, Word (n i)}

private lemma evalPos [∀ i, NeZero (s i)] (hs : Degree x s) (hn : Degree x n)
    (ha : PT x a) (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (evaluate canonical (s i) (a i) (v i)).val) := by
  have hc : PT x (fun i ↦ chunks (n i) (s i)) :=
    ((hn.bits.add hs.bits).sub (PT.const x 1)).div hs.bits
  let coeff := fun i (t : ℕ) ↦ (model (s i)).code (word (s i) ((v i).val / (2 ^ s i) ^ t))
  let node := fun i ↦ (model (s i)).code (word (s i) (a i))
  have ht : PF x node := decode (pack hs ha)
  have hp : PF x (fun i ↦
      ∑ t : Fin (chunks (n i) (s i)), coeff i t.val * node i ^ t.val) := by
    refine PF.sumFin _ hs hc ?_
    intro J y r hr t hu
    have hd := (hs.size.pull r hr).pow hu (hn.size.pull r hr) (fun j ↦ radix_le (t j))
    have hb := decode (pack (hs.pull r hr) ((hv.pull r hr).div hd))
    exact hb.mul ((ht.pull r hr).pow hu (hs.pull r hr)) (hs.pull r hr)
  refine encode (hp.congr fun i ↦ ?_)
  rw [evaluate, horner_eq, ← Fin.sum_univ_eq_sum_range]

theorem eval (hs : Degree x s) (hn : Degree x n) (ha : PT x a)
    (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (evaluate canonical (s i) (a i) (v i)).val) := by
  refine positive hs ?_
  intro J y r hr h
  exact evalPos (hs.pull r hr) (hn.pull r hr) (ha.pull r hr) (hv.pull r hr)

variable {m l k : I → ℕ} {z : ∀ i, Word (m i)} {u : ∀ i, Word (l i)} {w : ∀ i, Word (k i)}

private lemma quotPos [∀ i, NeZero (s i)] (hs : Degree x s)
    (hz : PT x (fun i ↦ (z i).val)) (hu : PT x (fun i ↦ (u i).val))
    (hw : PT x (fun i ↦ (w i).val)) :
    PT x (fun i ↦ (quotient canonical (s i) (z i) (u i) (w i)).val) := by
  have h₁ := (decode (pack hs (hz.div hs.size))).add (decode (pack hs hu)) hs
  have h₂ := (decode (pack hs hz)).add (decode (pack hs hw)) hs
  refine encode ((h₁.div h₂ hs).congr fun i ↦ ?_)
  exact (quotient_eq (model (s i)) (z i) (u i) (w i)).symm

theorem quot (hs : Degree x s) (hz : PT x (fun i ↦ (z i).val))
    (hu : PT x (fun i ↦ (u i).val)) (hw : PT x (fun i ↦ (w i).val)) :
    PT x (fun i ↦ (quotient canonical (s i) (z i) (u i) (w i)).val) := by
  refine positive hs ?_
  intro J y r hr h
  exact quotPos (hs.pull r hr) (hz.pull r hr) (hu.pull r hr) (hw.pull r hr)

end ExplicitRIP.Bounded.Sampler

#print axioms ExplicitRIP.Bounded.Sampler.eval
#print axioms ExplicitRIP.Bounded.Sampler.quot
