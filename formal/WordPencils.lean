import WordPencilTower
import PencilAlgorithm

/-! # Bounded programs for both prescribed matrix pencils

The program receives the integer level and extension length, the field-size
bound, and the indices. Its result is the exact code of a matrix entry for
the original first or second pencil, including all deterministic choices.
-/

open ExplicitRIP.RipSize ExplicitRIP.RipSize.Algorithm ExplicitRIP.Slope

namespace ExplicitRIP.Bounded

variable {I : Type} {x j E : I → ℕ}
  {u v : ∀ i, Fin (m (j i) (E i))}

theorem PencilWord.admissibleEval (a : ∀ i, Admissible (j i) (E i))
    {M : ℕ} (hM : 0 < M) (hdiv : M ∣ samplerM₂ 4459)
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ 2 ^ d (E i)))
    {z : ∀ i, Fin (2 ^ (n₀ (j i) (E i) / M))}
    (hz : PT x (fun i ↦ (z i).val)) (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PF x (fun i ↦ Pencils.choosePencil (80*j i) (n₀ (j i) (E i) / M) (d (E i))
      (b (j i)*M) (m (j i) (E i)) (z i) (u i) (v i)) := by
  obtain ⟨hk, hf, hl, hr, hm⟩ := parameters a M hj hE hq
  exact chooseEval hk hf hl hr hm (fun i ↦ Cost.valid_tower (a i) hM hdiv)
    (z := z) (u := u) (v := v) hz hu hv

theorem PT.firstPencil (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ 2 ^ d (E i)))
    {z : ∀ i, FirstColor (j i) (E i)}
    (hz : PT x (fun i ↦ (z i).val)) (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (Binary.code (80*j i)
      (Algorithm.firstPencil (j i) (E i) (z i) (u i) (v i))).val) :=
  PencilWord.admissibleEval a (samplerM₁_pos 4459) (dvd_mul_right _ 3200000)
    hj hE hq (z := z) (u := u) (v := v) hz hu hv

theorem PT.secondPencil (a : ∀ i, Admissible (j i) (E i))
    (hj : PT x j) (hE : PT x E) (hq : PT x (fun i ↦ 2 ^ d (E i)))
    {z : ∀ i, SecondColor (j i) (E i)}
    (hz : PT x (fun i ↦ (z i).val)) (hu : PT x (fun i ↦ (u i).val))
    (hv : PT x (fun i ↦ (v i).val)) :
    PT x (fun i ↦ (Binary.code (80*j i)
      (Algorithm.secondPencil (j i) (E i) (z i) (u i) (v i))).val) :=
  PencilWord.admissibleEval a (samplerM₂_pos 4459) dvd_rfl
    hj hE hq (z := z) (u := u) (v := v) hz hu hv

end ExplicitRIP.Bounded

#print axioms ExplicitRIP.Bounded.PencilWord.admissibleEval
#print axioms ExplicitRIP.Bounded.PT.firstPencil
#print axioms ExplicitRIP.Bounded.PT.secondPencil
