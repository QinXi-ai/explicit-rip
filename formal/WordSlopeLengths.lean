import WordFieldDefs
import BoundedPick
import SlopeAlgorithmLengths

/-! # Bounded programs for the sampler's field lengths

Each fixed stage has a fixed rational multiplier for its short blocks.
The prime-factor test selects the least accepted length. The uniform
additive gap bound also bounds the cardinality of the next field.
-/

open ExplicitRIP.Slope.Algorithm

namespace ExplicitRIP.Bounded.Degree

variable {I : Type} {x m n : I → ℕ}

theorem smaller (hm : Degree x m) (hn : PT x n) (h : ∀ i, n i ≤ m i) : Degree x n :=
  ⟨hn, (PT.const x 2).pow hn hm.size (fun i ↦ Nat.pow_le_pow_right (by decide) (h i))⟩

theorem scale (hm : Degree x m) (c : ℕ) : Degree x (fun i ↦ c * m i) :=
  ⟨(PT.const x c).mul hm.bits, (hm.size.pow_const c).congr fun i ↦ by
    rw [← pow_mul, Nat.mul_comm]⟩

theorem divide (hm : Degree x m) (c : ℕ) : Degree x (fun i ↦ m i / c) :=
  hm.smaller (hm.bits.div (PT.const x c)) (fun _ ↦ Nat.div_le_self _ _)

theorem addConst (hm : Degree x m) (c : ℕ) : Degree x (fun i ↦ m i + c) :=
  ⟨hm.bits.add (PT.const x c), (hm.size.mul (PT.const x (2 ^ c))).congr
    fun _ ↦ (pow_add _ _ _).symm⟩

private lemma fixedRatio (u : ℚ) :
    ∃ a d : ℕ, ∀ k : ℕ, ⌊u * k⌋₊ = (a * k) / d := by
  by_cases h : 0 ≤ u
  · have he : (u.num.toNat : ℚ) / u.den = u := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr h), Rat.num_div_den]
    refine ⟨u.num.toNat, u.den, fun k ↦ ?_⟩
    rw [← Rat.natFloor_natCast_div_natCast, Nat.cast_mul, mul_div_right_comm, he]
  · refine ⟨0, 1, fun k ↦ ?_⟩
    rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (Nat.cast_nonneg _))]
    simp

theorem left (hm : Degree x m) (b : ℕ) : Degree x (fun i ↦ leftBits b (m i)) := by
  obtain ⟨a, d, hd⟩ := fixedRatio (gainQ (rateQ b) / 200)
  have he : (fun i ↦ leftBits b (m i)) = (fun i ↦ (a * m i) / d) :=
    funext fun i ↦ by rw [leftBits, mul_div_right_comm, hd]
  rw [he]
  exact (hm.scale a).divide d

theorem right (hm : Degree x m) : Degree x (fun i ↦ rightBits (m i)) :=
  hm.divide 20480000

private lemma test (hm : PT x m) (hn : PT x n) : PB x (fun i ↦ accepted (m i) (n i)) :=
  ((PT.const x 1).lt hn).and ((hm.le ((PT.const x 2).mul hn)).and
    ((PT.const x 5120000).lt ((PT.const x 3).mul hn.minFac)))

theorem next (hm : Degree x m) : Degree x (fun i ↦ nextBits (m i)) := by
  obtain ⟨C, hC⟩ := search_bound
  have hle (i) : nextBits (m i) ≤ m i + C := by have := (hC (m i)).1; omega
  let P := fun i (t : Fin (m i + C + 1)) ↦ accepted (m i) t.val
  have hp : PT x (fun i ↦ first (P i)) := by
    refine PT.pickFin P ((hm.addConst C).bits.add (PT.const x 1)) ?_
    intro J y r hr t ht
    exact test (hm.bits.pull r hr) ht
  refine (hm.addConst C).smaller (hp.congr ?_) hle
  intro i
  have hmin : first (P i) ≤ nextBits (m i) :=
    first_le_of (P := P i) (a := ⟨_, Nat.lt_succ_of_le (hle i)⟩)
      ((accepted_iff _ _).mpr (nextBits_spec _))
  have hpass := first_spec (P := P i) (Nat.lt_succ_of_le (hmin.trans (hle i)))
  exact le_antisymm hmin (nextBits_min ((accepted_iff _ _).mp hpass))

theorem stage (hm : Degree x m) (B : ℕ) : Degree x (fun i ↦ stageBits (m i) B) := by
  induction B with
  | zero => exact hm
  | succ B ih => exact ih.next

end ExplicitRIP.Bounded.Degree

#print axioms ExplicitRIP.Bounded.Degree.left
#print axioms ExplicitRIP.Bounded.Degree.next
#print axioms ExplicitRIP.Bounded.Degree.stage
