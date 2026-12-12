import WordSlopeRun
import EntryAlgorithmColors

/-! # The two table entries at the actual base dimensions -/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.Geometry

namespace ExplicitRIP.Bounded

variable {I : Type} {x j E : I → ℕ}

theorem Sampler.sizes (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ q (E i))) :
    PT x (fun i ↦ batch (j i)) ∧ Degree x (fun i ↦ n₀ (j i) (E i)) ∧
    Degree x (fun i ↦ b (j i) * n₀ (j i) (E i)) ∧ Degree x (fun i ↦ 80 * j i) := by
  have hd : Degree x (fun i ↦ d (E i)) := ⟨(PT.const x 320000).mul hE, hq⟩
  have hle (i) : j i ≤ E i := (minimum_ge _).trans (a i).size
  have hb : PT x (fun i ↦ batch (j i)) :=
    (hd.smaller ((PT.const x 40).mul hj) (fun i ↦ Nat.mul_le_mul (by decide) (hle i))).size
  have hn : PT x (fun i ↦ n₀ (j i) (E i)) := hE.div ((PT.const x 10).mul hb)
  refine ⟨hb, hd.smaller hn ?_, ?_, hd.smaller ((PT.const x 80).mul hj)
    (fun i ↦ Nat.mul_le_mul (by decide) (hle i))⟩
  · exact fun _ ↦ (Nat.div_le_self _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 320000))
  · have he : (fun i ↦ b (j i) * n₀ (j i) (E i)) = (fun i ↦ d (E i)) :=
      funext fun i ↦ (a i).d_eq
    exact he.symm ▸ hd

namespace PT

theorem shortTable (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ q (E i)))
    {s : ∀ i, FirstSeed (j i)} {v : ∀ i, Alphabet (j i) (E i)}
    (hs : PT x (fun i ↦ (s i).val)) (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (Algorithm.shortTable (j i) (E i) (s i) (v i)).val) := by
  obtain ⟨hb, hn, _⟩ := Sampler.sizes a hj hE hq
  exact Sampler.short 4459 (seed := s) (v := v) hn hb hs hv

variable {v : ∀ i, V (Scalar (j i)) (m (j i) (E i))}

theorem longIndex (a : ∀ i, Admissible (j i) (E i))
    (hv : PT x (fun i ↦ (vectorIndex _ _ (v i)).val)) :
    PT x (fun i ↦ (Algorithm.longIndex (a i) (v i)).val) := hv

theorem longTable (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ q (E i)))
    {τ : ∀ i, SecondSeed (j i)} (hτ : PT x (fun i ↦ (τ i).val))
    (hv : PT x (fun i ↦ (Algorithm.longIndex (a i) (v i)).val)) :
    PT x (fun i ↦ (Algorithm.longTable (a i) (τ i) (v i)).val) := by
  obtain ⟨hb, hn, hw, _⟩ := Sampler.sizes a hj hE hq
  exact Sampler.long 4459 (seed := τ) (w := fun i ↦ Algorithm.longIndex (a i) (v i))
    hn hw hb hτ hv

end PT
end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.Sampler.sizes
#print axioms ExplicitRIP.Bounded.PT.shortTable
#print axioms ExplicitRIP.Bounded.PT.longIndex
#print axioms ExplicitRIP.Bounded.PT.longTable
