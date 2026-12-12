import WordSlopeEval
import WordSlopeLengths

/-! # Bounded programs for all fixed sampler depths

Induction on the fixed depth produces one program for all variable
input lengths and both seeds. It covers all lengths, including calls
outside the asymptotic regime of the statistical guarantee.
-/

open ExplicitRIP.Slope ExplicitRIP.Slope.Algorithm

namespace ExplicitRIP.Bounded.Sampler

variable {I : Type} {x n l a k t : I → ℕ} {v : ∀ i, Word (n i)}

/-- Check the two evaluations at abstract lengths. The recursion can
then use its defining equation without expanding the length formulas. -/
private theorem updateCost {s b₁ b₂ p q m : I → ℕ} {z : ∀ i, Word (m i)}
    (hs : Degree x s) (hu : Degree x b₁) (hw : Degree x b₂)
    (hp : Degree x p) (hq : Degree x q) (hn : Degree x n)
    (ha : PT x a) (hk : PT x k) (hz : PT x (fun i ↦ (z i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (update canonical (s i) (b₁ i) (b₂ i) (p i) (q i)
      (a i) (k i) (z i) (v i)).val) :=
  quot hs hz (eval hp hu hk (eval hu hn ha hv)) (eval hq hw hk (eval hw hn ha hv))

theorem iterate (B : ℕ) (hn : Degree x n) (hl : Degree x l) (ha : PT x a) (hk : PT x k)
    (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (run canonical (l i) (a i) (k i) (v i) B).val) := by
  induction B with
  | zero => exact eval hl hn ha hv
  | succ b ih =>
    have hm := hl.stage b
    have hu := hl.scale (blockFactor b * slopeSplit)
    have hw := hl.scale (blockFactor (b + 1))
    have hs := updateCost hm.next hu hw (hm.left b) (hm.left b).right hn ha hk ih hv
    exact hs.congr fun i ↦
      congrArg Fin.val (run.eq_2 canonical (l i) (a i) (k i) (v i) b).symm

theorem output (B : ℕ) (hn : Degree x n) (ht : Degree x t) (hk : PT x k) (ha : PT x a)
    (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (table canonical B (t i) (k i) (a i) (v i)).val) :=
  pack ht (iterate B hn (ht.scale (2 ^ B)) (ha.div hk) (ha.mod hk) hv)

theorem short (B : ℕ) {seed : ∀ i, Fin (k i ^ 2)} (hn : Degree x n)
    (hk : PT x k) (ha : PT x (fun i ↦ (seed i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (ExplicitRIP.Slope.Algorithm.first canonical B (k i) (n i) (seed i) (v i)).val) :=
  output B hn (hn.divide (samplerM₁ B)) hk ha hv

theorem long (B : ℕ) {seed : ∀ i, Fin (k i ^ 7)}
    {w : ∀ i, Word (samplerB (k i) * n i)} (hn : Degree x n)
    (hw : Degree x (fun i ↦ samplerB (k i) * n i)) (hk : PT x k)
    (ha : PT x (fun i ↦ (seed i).val)) (hv : PT x (fun i ↦ (w i).val)) :
    PT x (fun i ↦ (second canonical B (k i) (n i) (seed i) (w i)).val) :=
  output B hw (hn.divide (samplerM₂ B)) (hk.pow_const 3) ha hv

end ExplicitRIP.Bounded.Sampler

#print axioms ExplicitRIP.Bounded.Sampler.iterate
#print axioms ExplicitRIP.Bounded.Sampler.output
#print axioms ExplicitRIP.Bounded.Sampler.short
#print axioms ExplicitRIP.Bounded.Sampler.long
