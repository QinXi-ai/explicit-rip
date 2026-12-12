import WordAtomModulation
import EntryAlgorithmBase

/-! # Computing the complete atom sign at admissible dimensions -/

open ExplicitRIP.Geometry ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm

namespace ExplicitRIP.Bounded

variable {I : Type} {x j E : I → ℕ}

theorem PB.timesSign {u v : I → Bool}
    (hu : PB x (fun i ↦ u i = true)) (hv : PB x (fun i ↦ v i = true)) :
    PB x (fun i ↦ Algorithm.timesSign (u i) (v i) = true) :=
  (hu.iff hv).congr fun i ↦ by cases u i <;> cases v i <;> decide

/-- The auxiliary cubic field fits under the same order bound q as the
long vectors. A degree bound by itself would not suffice for field search. -/
theorem AtomWord.sizes (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ 2 ^ d (E i))) :
    Degree x (fun i ↦ 80*j i) ∧ PT x (fun i ↦ m (j i) (E i)) ∧
    Degree x (fun i ↦ 100*E i) ∧ Degree x (fun i ↦ Binary.cubicDegree (100*E i)) := by
  have hs {s : I → ℕ} (hs : PT x s) (he : ∀ i, s i ≤ d (E i)) : Degree x s :=
    ⟨hs, (PT.const x 2).pow hs hq (fun i ↦ Nat.pow_le_pow_right (by decide) (he i))⟩
  have hl := (PT.const x 100).mul hE
  have hc : PT x (fun i ↦ Binary.cubicDegree (100*E i)) :=
    ((PT.const x 2).mul ((((PT.const x 6400).mul hl).add (PT.const x 2)).div (PT.const x 6))).add
      (PT.const x 1)
  refine ⟨hs ((PT.const x 80).mul hj) ?_, (PT.const x 4000).mul (hE.div hj),
    hs hl (fun i ↦ Nat.mul_le_mul_right _ (by decide)), hs hc ?_⟩
  · exact fun i ↦ Nat.mul_le_mul (by decide) ((minimum_ge (j i)).trans (a i).size)
  · intro i
    have := (a i).E_pos
    unfold Binary.cubicDegree d
    omega

open AtomWord

theorem PB.atomBit [∀ i, NeZero (j i)] [∀ i, NeZero (E i)]
    (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ 2 ^ d (E i)))
    {g : ∀ i, Scalar (j i)}
    {B : ∀ i, V (Scalar (j i)) (m (j i) (E i)) → Mtx (Scalar (j i)) (m (j i) (E i))}
    {p w : ∀ i, Atom (Scalar (j i)) (m (j i) (E i)) (ModLabel (E i))}
    (hg : PF x g)
    (hp₁ : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (p i).1.1).val))
    (hp₂ : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (p i).1.2.1).val))
    (hp₃ : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (p i).1.2.2).val))
    (hp₄ : PF x (fun i ↦ (p i).2))
    (hw₁ : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (w i).1.1).val))
    (hw₂ : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (w i).1.2.1).val))
    (hw₃ : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (w i).1.2.2).val))
    (hw₄ : PF x (fun i ↦ (w i).2))
    (hB : ∀ {J : Type} {y : J → ℕ} (r : J → I), PT y (fun b ↦ x (r b)) →
      (u t : ∀ b, Fin (m (j (r b)) (E (r b)))) →
      PT y (fun b ↦ (u b).val) → PT y (fun b ↦ (t b).val) →
      PF y (fun b ↦ B (r b) (w (r b)).1.2.1 (u b) (t b))) :
    PB x (fun i ↦ Binary.atomBit (mod_size (a i)) (g i) (B i) (p i) (w i) = true) := by
  obtain ⟨hn, hr, hl, hc⟩ := AtomWord.sizes a hj hE hq
  have hQ : PT x (fun i ↦ Q (j i)) := hn.size.congr fun i ↦ (Q_bits (j i)).symm
  have hlen : PT x (fun i ↦ Q (j i) ^ m (j i) (E i)) :=
    hq.congr fun i ↦ (a i).field_card.symm
  have hread {v : ∀ i, V (Scalar (j i)) (m (j i) (E i))}
      (hv : PT x (fun i ↦ (vectorIndex (j i) (m (j i) (E i)) (v i)).val)) :
      ReadVec x v := ReadVec.ofIndex hQ hlen (v := v) hv
  have h₁ := hread (v := fun i ↦ (w i).1.1) hw₁
  have h₂ := hread (v := fun i ↦ (w i).1.2.1) hw₂
  have h₃ := hread (v := fun i ↦ (w i).1.2.2) hw₃
  have hmid := AtomWord.middle hn hr (B := B) (p := fun i ↦ (p i).1) (w := fun i ↦ (w i).1)
    hg (hread hp₁) (hread hp₂) (hread hp₃) h₁ h₂ h₃ hB
  have hmod := AtomWord.modulation hn hr hl hc (fun i ↦ mod_size (a i))
    (w := fun i ↦ (w i).1.2) h₂ h₃ hw₄ hp₄
  exact hmid.timesSign hmod

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PB.timesSign
#print axioms ExplicitRIP.Bounded.AtomWord.sizes
#print axioms ExplicitRIP.Bounded.PB.atomBit
