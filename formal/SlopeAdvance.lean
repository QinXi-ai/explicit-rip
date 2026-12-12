import SlopeAdvanceStep

/-!
# Extending a stage by two binary evaluations and a slope

The new prefix records the previous prefix and the two fresh blocks
of lengths b1 and b2. All encoders are selected by cardinalities
before a source distribution is supplied.
-/

namespace ExplicitRIP.Slope
noncomputable section

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]

private lemma binary_evaluations {l a : ℕ} (hl : 0 < l)
    (hx : Fintype.card Ω ≤ (2^l)^a) (hi : Fintype.card I ≤ 2^l) :
    ∃ E : I → Ω → Fin (2^l), Recovers E a := by
  apply exists_binary_code hl (Fintype.card_fin _)
  · rwa [Fintype.card_fin]
  · rwa [Fintype.card_fin]

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]

omit [Field F] [DecidableEq F] in
private lemma bit_embedding {l ν : ℕ} (hF : Fintype.card F = 2^ν) (hl : l ≤ ν) :
    Nonempty (Fin (2^l) ↪ F) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, hF]
  exact Nat.pow_le_pow_right (by decide) hl

/-- One step of entropy growth with the full unnormalized loss over
seed pairs. The four-list estimate and the scalar error are explicit
inputs, independent of the source law. -/
theorem HasStage.advance {m s ν b1 b2 l1 l2 a1 a2 d1 d2 N : ℕ}
    {u r L r₀ σ e W ε : ℝ}
    (h : HasStage Ω I J m s u r L) (hF : Fintype.card F = 2^ν)
    (hfour : FourLists F N W) (hW : 1 ≤ W) (hm : m ≤ 2*ν)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hl1ν : l1 ≤ ν) (hl2ν : l2 ≤ ν)
    (hI1 : Fintype.card I ≤ 2^b1) (hI2 : Fintype.card I ≤ 2^b2)
    (hJ1 : Fintype.card J ≤ 2^l1) (hJ2 : Fintype.card J ≤ 2^l2)
    (hΩ1 : Fintype.card Ω ≤ (2^b1)^a1) (hΩ2 : Fintype.card Ω ≤ (2^b2)^a2)
    (hd1 : 2^b1 ≤ (2^l1)^d1) (hd2 : 2^b2 ≤ (2^l2)^d2)
    (hu : 0 ≤ u) (hNτ : 1 ≤ (N : ℝ)*atom (r+e) ν)
    (herr : (2 : ℝ)^(3*l1+2*l2) * ((N : ℝ)^2/W + N) * atom r m +
      (2*(2 : ℝ)^l2+1)*atom σ l1 + 2*atom σ l2 ≤ ε) :
    HasStage Ω I J ν (s+b1+b2) u (r+e)
      (L + (Fintype.card J : ℝ) *
        (evalCost I Unit a1 u (atom r₀ b1) + evalCost I Unit a2 u (atom r₀ b2)) +
        (Fintype.card I : ℝ) *
        (evalCost J (Fin (2^s)) d1 (atom r₀ b1) (atom σ l1) +
         evalCost J (Fin (2^(s+b1))) d2 (atom r₀ b2) (atom σ l2)) +
        (Fintype.card I : ℝ) * Fintype.card J * ε) := by
  obtain ⟨P,X,_,_,_,hP,hX,p,Z,hZ,hS⟩ := h
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin (2^s)) by rwa [Fintype.card_fin])
  obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card X ≤ Fintype.card (F × F) by
      rw [hX, Fintype.card_prod, hF, ← pow_add, ← two_mul]
      exact Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨f⟩ := bit_embedding hF hl1ν
  obtain ⟨g⟩ := bit_embedding hF hl2ν
  obtain ⟨E,hE⟩ := binary_evaluations hb1 hΩ1 hI1
  obtain ⟨D,hD⟩ := binary_evaluations hb2 hΩ2 hI2
  obtain ⟨G,hG⟩ := binary_evaluations (Ω := Fin (2^b1)) hl1 (by rwa [Fintype.card_fin]) hJ1
    (a := d1)
  obtain ⟨H,hH⟩ := binary_evaluations (Ω := Fin (2^b2)) hl2 (by rwa [Fintype.card_fin]) hJ2
    (a := d2)
  let p' (i : I) (x : Ω) := ι (p i x)
  have hZ' (i j x y) (he : p' i x = p' i y) := hZ i j x y (ι.injective he)
  let q (i : I) (x : Ω) := ((p' i x,E i x),D i x)
  let Y (i : I) (j : J) (x : Ω) := slope (pad (Z i j x)) (f (G j (E i x))) (g (H j (D i x)))
  refine ⟨(Fin (2^s) × Fin (2^b1)) × Fin (2^b2), F, inferInstance, inferInstance,
    inferInstance, ?_, hF, q, Y, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, pow_add, le_refl]
  · intro i j x y he
    have he₁ := congrArg Prod.fst he
    have hz := hZ' i j x y (congrArg Prod.fst he₁)
    have he₂ : E i x = E i y := congrArg Prod.snd he₁
    have he₃ : D i x = D i y := congrArg Prod.snd he
    unfold Y
    rw [hz, he₂, he₃]
  · have hstep := hS.advance p' hZ' pad f g E D G H hE hD hG hH hfour hW hu
      (atom_pos r m).le (atom_pos r₀ b1) (atom_pos r₀ b2) (atom_pos σ l1) (atom_pos σ l2)
      (atom_pos (r+e) ν) hNτ (ε := ε) (by
        simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add,
          Nat.mul_comm l1 3, Nat.mul_comm l2 2]
        exact herr)
    simpa only [evalCost, Fintype.card_prod, Fintype.card_fin, pow_add] using hstep

end
end ExplicitRIP.Slope

#print axioms ExplicitRIP.Slope.HasStage.advance

