import PencilCostBounds

/-! # Exact lengths and bit capacities for every search in a binary tower -/

open ExplicitRIP.Slope ExplicitRIP.RipSize.Algorithm.Pencils

namespace ExplicitRIP.RipSize.Algorithm.Cost

variable {j E M : ℕ}

/-- K has 80j bits, the node field has f bits, and the last two fields
have d and 2d bits. Each searched vector encodes just one field element. -/
theorem word_lengths (a : Admissible j E) (hM : 0 < M) (h : M ∣ samplerM₂ 4459) :
    let f := n₀ j E / M
    let r := b j * M
    let X := Listing.bits (80*j)
    let Y := Listing.bits f
    X.all.length = Q j ∧ Y.all.length = 2^f ∧
    (Listing.bits (d E)).all.length = q E ∧
    (Listing.bits (2*d E)).all.length = q E ^ 2 ∧
    (X.words (m j E/r)).all.length = 2^f ∧
    (X.words (m j E)).all.length = q E ∧
    (Y.words r).all.length = q E ∧
    (Y.words (2*r)).all.length = q E ^ 2 := by
  obtain ⟨hk,hh,hu,_⟩ := dimensions a hM h
  dsimp only
  rw [words_length,words_length,words_length,words_length]
  simp only [Listing.all_length,Binary.card,← Q_bits,hu,hk,hh,true_and]
  constructor
  · rfl
  · constructor
    · rw [q,← pow_mul,mul_comm 2]
    · rw [mul_comm 2,pow_mul,hh]

theorem degree_caps (a : Admissible j E) (hM : 0 < M) (h : M ∣ samplerM₂ 4459) :
    let f := n₀ j E / M
    let r := b j * M
    80*j ≤ d E ∧ f ≤ d E ∧ m j E / r ≤ d E ∧ 2*r ≤ 2*d E ∧
    (∀ i < m j E, (Q j)^i < q E) ∧
    (∀ i < r, (2^f)^i < q E) ∧
    (∀ i < 2*r, (2^f)^i < q E ^ 2) := by
  obtain ⟨hk,hh,_,hk',hh',hr,hm,_⟩ := dimensions a hM h
  have hp := Nat.mul_pos (b_pos j) hM
  have hf : n₀ j E / M * (b j * M) = d E := by
    rw [← a.d_eq,mul_left_comm,Nat.div_mul_cancel (h.trans a.sampler_dvd)]
  refine ⟨(Nat.le_mul_of_pos_right _ (hp.trans_le hr)).trans_eq a.field_degree,
    (Nat.le_mul_of_pos_right _ hp).trans_eq hf, (Nat.div_le_self _ _).trans hm,
    Nat.mul_le_mul_left _ (hr.trans hm),?_,?_,?_⟩
  · exact fun i hi ↦ (Nat.pow_lt_pow_right hk' hi).trans_eq hk
  · exact fun i hi ↦ (Nat.pow_lt_pow_right hh' hi).trans_eq hh
  · intro i hi
    refine (Nat.pow_lt_pow_right hh' hi).trans_eq ?_
    rw [mul_comm 2,pow_mul,hh]

/-- All field codes, including those at the top of a tower, fit in 2d bits. -/
theorem code_width {s : ℕ} (hs : s ≤ 2*d E) (x : Binary.Scalar s) :
    (Binary.code s x).val < q E ^ 2 := by
  rw [q,← pow_mul,mul_comm (d E)]
  exact (Binary.code s x).isLt.trans_le (Nat.pow_le_pow_right (by decide) hs)

/-- Even a counter for the combined search budget fits in this many bits. -/
theorem counter_width (E : ℕ) : 114*(q E)^8 < 2^(7 + 8*d E) := by
  rw [pow_add,q,← pow_mul,mul_comm 8]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

end ExplicitRIP.RipSize.Algorithm.Cost

#print axioms ExplicitRIP.RipSize.Algorithm.Cost.word_lengths
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.degree_caps
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.code_width
#print axioms ExplicitRIP.RipSize.Algorithm.Cost.counter_width
