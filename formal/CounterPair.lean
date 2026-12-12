import CounterArithmetic
import CounterPairFacts

/-! # Pairing, its projections and exclusive or on elementary counters

The square root is the largest successful trial through the current loop
index. For exclusive or the state consists of the low bits already read.
Only capped place values are computed.
-/

namespace ExplicitRIP.Bounded.PC

open CounterPair

variable {I : Type} {X : I → Store} {S f g : I → ℕ}

theorem pair (hf : PC X S f) (hg : PC X S g) :
    PC X S (fun i ↦ Nat.pair (f i) (g i)) :=
  (hf.lt hg).ite ((hg.mul hg).add hf) (((hf.mul hf).add hf).add hg)

theorem sqrt (hf : PC X S f) : PC X S (fun i ↦ Nat.sqrt (f i)) := by
  let v := fun i t ↦ Min.min (Nat.sqrt (f i)) t
  have hv : PC X S (fun i ↦ v i (f i)) := by
    refine PC.loop v hf ?_ hf.bound ?_ ?_
    · exact (PC.const X S 0).congr fun _ ↦ (Nat.min_zero _).symm
    · exact fun _ _ ht ↦ (min_le_right _ _).trans ht
    · intro J Y r lift t ht _ hu
      exact (((ht.succ.mul ht.succ).le (lift hf)).ite ht.succ hu).congr
        fun _ ↦ sqrt_step _ _
  exact hv.congr fun _ ↦ min_eq_left (Nat.sqrt_le_self _)

theorem left (hf : PC X S f) : PC X S (fun i ↦ (Nat.unpair (f i)).1) := by
  have hs := hf.sqrt
  have hr := hf.sub (hs.mul hs)
  refine ((hr.lt hs).ite hr hs).congr ?_
  intro i
  simp only [Nat.unpair]
  split <;> rfl

theorem right (hf : PC X S f) : PC X S (fun i ↦ (Nat.unpair (f i)).2) := by
  have hs := hf.sqrt
  have hr := hf.sub (hs.mul hs)
  refine ((hr.lt hs).ite hs (hr.sub hs)).congr ?_
  intro i
  simp only [Nat.unpair]
  split <;> rfl

theorem xor (hf : PC X S f) (hg : PC X S g) : PC X S (fun i ↦ f i ^^^ g i) := by
  let v := fun i t ↦ (f i ^^^ g i) % 2^t
  have hn := hf.add hg
  have hv : PC X S (fun i ↦ v i (f i + g i)) := by
    refine PC.loop v hn ?_ hn.bound ?_ ?_
    · exact (PC.const X S 0).congr fun _ ↦ (Nat.mod_one _).symm
    · exact fun _ _ _ ↦ (Nat.mod_le _ _).trans (xor_le_sum _ _)
    · intro J Y r lift t ht _ hu
      have two := PC.const Y (S ∘ r) 2
      have d := two.powMin ht (lift hn.succ)
      have bit := (((lift hf).div d).add ((lift hg).div d)).mod two
      exact (hu.add (d.mul bit)).congr fun _ ↦ xor_step _ _ _
  exact hv.congr fun _ ↦ xor_end _ _

end ExplicitRIP.Bounded.PC

#print axioms ExplicitRIP.Bounded.PC.pair
#print axioms ExplicitRIP.Bounded.PC.sqrt
#print axioms ExplicitRIP.Bounded.PC.left
#print axioms ExplicitRIP.Bounded.PC.right
#print axioms ExplicitRIP.Bounded.PC.xor
